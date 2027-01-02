/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Tactic.Group

/-!
# Maps to a group extension up to conjugation by the kernel

Let `1 → N → E → G → 1` be a group extension. Homomorphisms to `E` that are constructed from
cohomology classes are often unique, and compatible with each other, only up to conjugation by an
element of `N`. This file defines this relation, for arbitrary maps `f, g : X → E`, and shows that
it is an equivalence relation that is preserved by composition on both sides.

For the sections of the extension that are homomorphisms, the relation is Mathlib's
`GroupExtension.IsConj` (`GroupExtension.isConj_iff_isKerConj`).

## Main definitions

* `GroupExtension.IsKerConj S f g`: the map `f` is the conjugate of `g` by an element of the kernel
  of `S`.

## Main results

* `GroupExtension.IsKerConj.refl`, `GroupExtension.IsKerConj.symm`,
  `GroupExtension.IsKerConj.trans`: it is an equivalence relation.
* `GroupExtension.IsKerConj.comp`, `GroupExtension.IsKerConj.map`: it is preserved by composition
  with a map to the source, and with a homomorphism of groups that maps kernel to kernel.
* `GroupExtension.IsKerConj.rightHom_eq`, `GroupExtension.IsKerConj.map_eq`: conjugate maps have the
  same composite with the projection to `G`, and with every homomorphism to a commutative monoid.
* `GroupExtension.IsKerConj.eq_inl_iff`: if `N` is commutative, they take the same values in `N`.
-/

public section

namespace GroupExtension

variable {N E G N' E' G' X Y : Type*} [Group N] [Group E] [Group G] [Group N'] [Group E'] [Group G']
  {S : GroupExtension N E G} {S' : GroupExtension N' E' G'} {f g h : X → E}

variable (S) in
/-- Two maps to the middle group of an extension `S` are *conjugate under the kernel* if the first
is the conjugate of the second by one element of the kernel. -/
def IsKerConj (f g : X → E) : Prop :=
  ∃ n : N, ∀ x, f x = S.inl n * g x * (S.inl n)⁻¹

theorem isKerConj_iff : S.IsKerConj f g ↔ ∃ n : N, ∀ x, f x = S.inl n * g x * (S.inl n)⁻¹ :=
  Iff.rfl

/-- Two splittings are conjugate in the sense of Mathlib's `GroupExtension.IsConj` exactly when
they are conjugate under the kernel as maps. -/
theorem isConj_iff_isKerConj {s s' : S.Splitting} : S.IsConj s s' ↔ S.IsKerConj s s' :=
  exists_congr fun _ ↦ funext_iff

namespace IsKerConj

@[refl]
protected theorem refl (f : X → E) : S.IsKerConj f f :=
  ⟨1, fun x ↦ by simp⟩

@[symm]
protected theorem symm (hfg : S.IsKerConj f g) : S.IsKerConj g f := by
  obtain ⟨n, hn⟩ := hfg
  exact ⟨n⁻¹, fun x ↦ by rw [hn, map_inv]; group⟩

@[trans]
protected theorem trans (hfg : S.IsKerConj f g) (hgh : S.IsKerConj g h) : S.IsKerConj f h := by
  obtain ⟨m, hm⟩ := hfg
  obtain ⟨n, hn⟩ := hgh
  exact ⟨m * n, fun x ↦ by rw [hm, hn, map_mul]; group⟩

/-- Maps that are conjugate under the kernel remain so after composition with a map to their
source. -/
protected theorem comp (hfg : S.IsKerConj f g) (φ : Y → X) :
    S.IsKerConj (fun y ↦ f (φ y)) fun y ↦ g (φ y) :=
  hfg.imp fun _ hn y ↦ hn (φ y)

/-- A homomorphism that maps the kernel of `S` to the kernel of `S'` preserves conjugacy under the
kernel. -/
protected theorem map (hfg : S.IsKerConj f g) (φ : E →* E')
    (hφ : ∀ n, φ (S.inl n) ∈ S'.inl.range) :
    S'.IsKerConj (fun x ↦ φ (f x)) fun x ↦ φ (g x) := by
  obtain ⟨n, hn⟩ := hfg
  obtain ⟨n', hn'⟩ := hφ n
  exact ⟨n', fun x ↦ by simp only [hn, map_mul, map_inv, hn']⟩

/-- Conjugation by an element over `1` does not change the image in the quotient. -/
theorem rightHom_eq (hfg : S.IsKerConj f g) (x : X) : S.rightHom (f x) = S.rightHom (g x) := by
  obtain ⟨n, hn⟩ := hfg
  simp [hn]

/-- Homomorphisms to a commutative monoid do not distinguish maps that are conjugate under the
kernel. -/
theorem map_eq {M : Type*} [CommMonoid M] (hfg : S.IsKerConj f g) (φ : E →* M) (x : X) :
    φ (f x) = φ (g x) := by
  obtain ⟨n, hn⟩ := hfg
  exact isConj_iff_eq.1 (φ.map_isConj (isConj_iff.2 ⟨_, (hn x).symm⟩)).symm

theorem eq_one_iff (hfg : S.IsKerConj f g) (x : X) : f x = 1 ↔ g x = 1 := by
  obtain ⟨n, hn⟩ := hfg
  rw [hn, conj_eq_one_iff]

/-- If the kernel is commutative, maps that are conjugate under it take the same values in the
kernel. -/
theorem eq_inl_iff {N : Type*} [CommGroup N] {S : GroupExtension N E G} (hfg : S.IsKerConj f g)
    (x : X) {n : N} : f x = S.inl n ↔ g x = S.inl n := by
  obtain ⟨m, hm⟩ := hfg
  have h : S.inl n = S.inl m * S.inl n * (S.inl m)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
  rw [hm, h, mul_left_inj, mul_right_inj, ← h]

end IsKerConj

end GroupExtension
