/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.LinearAlgebra.RootSystem.BaseChange.WeylGroup

/-!
# The action of the extended affine Weyl group after extension of scalars

Let `P` be a root pairing over `R` with coweight space `N`, finite and free weight space `M`, Weyl
group `W` and coweight lattice `P∨ = P.coweightLattice`, and let `S` be an `R`-algebra with
`algebraMap R S` injective. An element `f` of the extended affine Weyl group `P∨ ⋊ W` acts on
`S ⊗ N` through its base change (`AffineMap.baseChange`), the affine map with linear part `S ⊗ f₀`
and value `1 ⊗ f 0` at `0`. This file identifies the linear parts `S ⊗ f₀` with the elements of the
Weyl group of `P.flip.baseChange S`, the extension of the dual root pairing. For a root datum and
`S = ℚ` this describes the action of the Iwahori–Weyl group on the rational apartment.

## Main results

* `RootPairing.exists_baseChange_linear_eq_weylGroup_smul`: `S ⊗ f₀` is the action of an element of
  the Weyl group of the extension.
* `RootPairing.exists_mem_extendedAffineWeylGroup_baseChange_linear_eq_smul`: every element of that
  Weyl group arises, with any translation part in the coweight lattice.
* `RootPairing.baseChange_affineCoreflection`: the base change of an affine reflection.
* `RootPairing.exists_mem_affineWeylGroup_baseChange_eq`: the affine Weyl group of the extension
  consists of base changes of elements of the affine Weyl group.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.
-/

public section

open Set TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R M] [Module.Finite R M]

/-- The linear part of an element of the extended affine Weyl group acts on `S ⊗ N` as an element of
the Weyl group. -/
theorem exists_baseChange_linear_eq_weylGroup_smul {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) :
    ∃ u : (P.flip.baseChange S).weylGroup,
      ∀ y, f.linear.toLinearMap.baseChange S y = u • y := by
  obtain ⟨u, hu⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp hf).1
  refine ⟨weylGroupTensorEquiv P.flip S u, fun y ↦ ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [weylGroupTensorEquiv_smul_tmul, hu, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- Every element of the Weyl group acting on `S ⊗ N`, together with any translation part in the
coweight lattice, comes from an element of the extended affine Weyl group. -/
theorem exists_mem_extendedAffineWeylGroup_baseChange_linear_eq_smul
    (u : (P.flip.baseChange S).weylGroup) {x : N} (hx : x ∈ P.coweightLattice) :
    ∃ f ∈ P.extendedAffineWeylGroup, f 0 = x ∧
      ∀ y, f.linear.toLinearMap.baseChange S y = u • y := by
  let f₀ : N ≃ₗ[R] N := Equiv.weightHom P.flip ((weylGroupTensorEquiv P.flip S).symm u)
  have hf₀ : f₀ ∈ Subgroup.closure (range P.coreflection) := by
    rw [funext P.coreflection_eq_flip_reflection, ← P.flip.range_weylGroup_weightHom]
    exact ⟨_, MonoidHom.domRestrict_apply ..⟩
  let f : N ≃ᵃ[R] N := f₀.toAffineEquiv.trans (AffineEquiv.constVAdd R N x)
  have h0 : f 0 = x := by simp [f]
  have hlin : f.linear = f₀ := LinearEquiv.ext fun t ↦
    add_right_cancel ((f.apply_eq_linear_add t).symm.trans (by simp [f, add_comm]))
  refine ⟨f, P.mem_extendedAffineWeylGroup_iff.mpr ⟨hlin ▸ hf₀, h0 ▸ hx⟩, h0, fun y ↦ ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    rw [weylGroupTensorEquiv_symm_smul_tmul, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap, hlin, Equiv.weightHom_apply_eq_smul, Subgroup.smul_def]
  | add t t' ht ht' => rw [map_add, ht, ht', smul_add]

section AffineWeylGroup

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R N] [Module.Finite R N]

/-- The base change of the reflection in the hyperplane `αᵢ = c` is the reflection in the hyperplane
`αᵢ = c` of the extension. -/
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
    exact ⟨_, P.affineCoreflection_mem_affineWeylGroup i k, by
      simp [baseChange_affineCoreflection]⟩
  | one => exact ⟨1, one_mem _, AffineMap.baseChange_id S⟩
  | mul f g _ _ hf hg =>
    obtain ⟨f', hf', hf⟩ := hf
    obtain ⟨g', hg', hg⟩ := hg
    refine ⟨f' * g', mul_mem hf' hg', ?_⟩
    rw [AffineMap.baseChange_mul, hf, hg]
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

end AffineWeylGroup

end RootPairing
