/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Base change of the affine Weyl group

Let `P` be a root pairing over `R` with weight space `M` and coweight space `N`, and let `S` be a
faithful `R`-algebra. The base change to `S ⊗ N` of an affine reflection of `N` is an affine
reflection for the extension `P.baseChange S`. It follows that the affine Weyl group of the
extension consists of base changes of elements of the affine Weyl group of `P`.

## Main results

* `RootPairing.baseChange_affineCoreflection`: the base change of an affine reflection.
* `RootPairing.root'_baseChange_apply_eq_add`: the values of the roots on the image of a point under
  the base change of an affine map.
* `RootPairing.exists_mem_affineWeylGroup_baseChange_eq`: every element of the affine Weyl group of
  the extension is a base change.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.
-/

public section

open Set TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R N] [Module.Finite R N]

/-- The base change of the reflection in the hyperplane `αᵢ = c` is the reflection in the hyperplane
`αᵢ = c` of the extension. -/
@[simp]
theorem baseChange_affineCoreflection (i : ι) (c : R) :
    (P.affineCoreflection i c).toAffineMap.baseChange S =
      ((P.baseChange S).affineCoreflection i (algebraMap R S c)).toAffineMap := by
  refine (AffineMap.eq_baseChange_iff.mpr fun x ↦ ?_).symm
  simp [affineCoreflection_apply, tmul_add]

/-- If the affine map `f` carries the root functional `αᵢ` to `αⱼ + c`, so does its base
change. -/
theorem root'_baseChange_apply_eq_add {f : N →ᵃ[R] N} {i j : ι} {c : R}
    (hf : ∀ x, P.root' i (f x) = P.root' j x + c) (y : S ⊗[R] N) :
    (P.baseChange S).root' i (f.baseChange S y) =
      (P.baseChange S).root' j y + algebraMap R S c := by
  have h0 : P.root' i (f 0) = c := by simpa using hf 0
  have hlin (x : N) : P.root' i (f.linear x) = P.root' j x := by
    have h := hf x
    rwa [congrFun f.decomp x, Pi.add_apply, map_add, h0, add_left_inj] at h
  rw [AffineMap.baseChange_apply, map_add]
  congr 1
  · induction y using TensorProduct.inductionOn with
    | tmul a x => simp [hlin]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  · simp [h0]

/-- Every element of the affine Weyl group of the extension is the base change of an element of the
affine Weyl group. -/
theorem exists_mem_affineWeylGroup_baseChange_eq {f : S ⊗[R] N ≃ᵃ[S] S ⊗[R] N}
    (hf : f ∈ (P.baseChange S).affineWeylGroup) :
    ∃ g ∈ P.affineWeylGroup, g.toAffineMap.baseChange S = f.toAffineMap := by
  rw [affineWeylGroup_def] at hf
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨⟨i, k⟩, rfl⟩ := hf
    exact ⟨_, P.affineCoreflection_mem_affineWeylGroup i k, by simp⟩
  | one =>
    refine ⟨1, one_mem _, ?_⟩
    rw [AffineEquiv.one_def, AffineEquiv.coe_refl_to_affineMap, AffineMap.baseChange_id,
      AffineEquiv.one_def, AffineEquiv.coe_refl_to_affineMap]
  | mul f g _ _ hf hg =>
    obtain ⟨f', hf', hf⟩ := hf
    obtain ⟨g', hg', hg⟩ := hg
    refine ⟨f' * g', mul_mem hf' hg', ?_⟩
    rw [AffineEquiv.baseChange_toAffineMap_mul, hf, hg]
    ext y
    simp
  | inv f _ hf =>
    obtain ⟨g, hg, hf⟩ := hf
    refine ⟨g⁻¹, inv_mem hg, AffineMap.ext fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := f.surjective y
    have h : (g⁻¹).toAffineMap.comp g.toAffineMap = AffineMap.id R N := by
      ext x
      simp [AffineEquiv.inv_def]
    have h' := congr($hf y)
    rw [AffineEquiv.coe_toAffineMap] at h'
    rw [← h', ← AffineMap.comp_apply, ← AffineMap.baseChange_comp, h, AffineMap.baseChange_id, h']
    simp [AffineEquiv.inv_def]

end RootPairing
