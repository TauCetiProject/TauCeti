/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic

/-!
# The affine Weyl group in semisimple rank one

Let `P` be a finite, reduced root pairing whose base has a single simple root `α`. Its roots are
`α` and `-α`, and its affine Weyl group consists of the translations by the integer multiples of
`α^∨` and of their composites with the reflection `s_α`. So the orbit of `x` is
`{x + m α^∨} ∪ {s_α x + m α^∨}`, for `m` an integer.

The pairing need not be a root system: vectors on which `α` vanishes are allowed, as in the root
datum of `GL₂`. Reducedness cannot be dropped: if `2α` is also a root, its coroot is `α^∨ / 2`, and
the translation by `α^∨ / 2` lies in the affine Weyl group.

## Main results

* `RootPairing.Base.eq_or_eq_reflectionPerm_of_support_eq_singleton`: the roots are `α` and `-α`.
* `RootPairing.Base.exists_mem_affineWeylGroup_apply_eq_iff`: the orbits of the affine Weyl group.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] {P : RootPairing ι R M N} [P.IsReduced] {b : P.Base}

/-- **In semisimple rank one the roots are `α` and `-α`**: if a finite, reduced root pairing has a
base with a single simple root `αᵢ`, every root is `αᵢ` or `-αᵢ`. -/
theorem eq_or_eq_reflectionPerm_of_support_eq_singleton {i : ι} (h : b.support = {i}) (j : ι) :
    j = i ∨ j = P.reflectionPerm i i := by
  have : Nonempty ι := ⟨i⟩
  let := P.indexNeg
  -- a positive root is at most as high as the highest root, which is `αᵢ`
  have key (k : ι) (hk : b.IsPos k) : k = i := by
    have h1 := b.height_le_height_highestRoot k
    have hi : i ∈ b.support := h ▸ Finset.mem_singleton_self i
    rw [highestRoot_eq_of_support_eq_singleton h, b.height_one_of_mem_support hi] at h1
    have h2 : k ∈ b.support := b.height_eq_one_iff.mp (by rw [isPos_iff] at hk; omega)
    rwa [h, Finset.mem_singleton] at h2
  rcases IsPos.or_neg b j with hj | hj
  · exact .inl (key j hj)
  · refine .inr (P.root.injective ?_)
    rw [root_reflectionPerm_self, ← key _ hj, root_neg_index, neg_neg]

/-- An element of the affine Weyl group in semisimple rank one is a translation by a multiple of
`αᵢ^∨`, or the reflection `sᵢ` followed by one. -/
private theorem exists_forall_apply_eq {i : ι} (h : b.support = {i}) (f : P.affineWeylGroup) :
    ∃ m : ℤ, (∀ x, f.val x = x + (m : R) • P.coroot i) ∨
      ∀ x, f.val x = x - P.root' i x • P.coroot i + (m : R) • P.coroot i := by
  have h2 : P.root' i (P.coroot i) = 2 := by rw [root'_coroot_eq_pairing, pairing_same]
  induction f using P.affineWeylGroup_induction with
  | mem j k =>
    rcases eq_or_eq_reflectionPerm_of_support_eq_singleton h j with rfl | rfl
    · exact ⟨k, .inr fun x ↦ by simp only [affineCoreflection_apply_eq_sub]; module⟩
    · refine ⟨-k, .inr fun x ↦ ?_⟩
      simp only [affineCoreflection_apply_eq_sub, root'_reflectionPerm_self,
        coroot_reflectionPerm, coreflection_apply_self, LinearMap.neg_apply, Int.cast_neg]
      module
  | one => exact ⟨0, .inl fun x ↦ by simp⟩
  | mul f g hf hg =>
    obtain ⟨m, hm | hm⟩ := hf <;> obtain ⟨n, hn | hn⟩ := hg
    · refine ⟨m + n, .inl fun x ↦ ?_⟩
      rw [Subgroup.coe_mul, AffineEquiv.mul_def, AffineEquiv.trans_apply, hn, hm, Int.cast_add]
      module
    · refine ⟨m + n, .inr fun x ↦ ?_⟩
      rw [Subgroup.coe_mul, AffineEquiv.mul_def, AffineEquiv.trans_apply, hn, hm, Int.cast_add]
      module
    · refine ⟨m - n, .inr fun x ↦ ?_⟩
      rw [Subgroup.coe_mul, AffineEquiv.mul_def, AffineEquiv.trans_apply, hn, hm, Int.cast_sub,
        map_add, map_smul, h2, smul_eq_mul]
      module
    · refine ⟨m - n, .inl fun x ↦ ?_⟩
      rw [Subgroup.coe_mul, AffineEquiv.mul_def, AffineEquiv.trans_apply, hn, hm, Int.cast_sub,
        map_add, map_sub, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul]
      module

/-- **The orbits of the affine Weyl group in semisimple rank one**: if a finite, reduced root
pairing has a base with a single simple root `αᵢ`, then `y` is in the orbit of `x` exactly when
`y = x + m αᵢ^∨` or `y = sᵢ x + m αᵢ^∨` for an integer `m`. -/
theorem exists_mem_affineWeylGroup_apply_eq_iff {i : ι} (h : b.support = {i}) {x y : N} :
    (∃ f ∈ P.affineWeylGroup, f x = y) ↔
      ∃ m : ℤ, y = x + (m : R) • P.coroot i ∨ y = P.coreflection i x + (m : R) • P.coroot i := by
  simp only [coreflection_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨m, hm | hm⟩ := exists_forall_apply_eq h ⟨f, hf⟩
    exacts [⟨m, .inl (hm x)⟩, ⟨m, .inr (hm x)⟩]
  · rintro ⟨m, rfl | rfl⟩
    · refine ⟨AffineEquiv.constVAdd R N ((m : R) • P.coroot i),
        P.constVAdd_mem_affineWeylGroup ?_, by simp [add_comm]⟩
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ m (Submodule.subset_span ⟨i, rfl⟩)
    · refine ⟨P.affineCoreflection i m, P.affineCoreflection_mem_affineWeylGroup i m, ?_⟩
      rw [affineCoreflection_apply_eq_sub, sub_smul]
      abel

end RootPairing.Base
