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
extension is the image of the affine Weyl group of `P` under base change.

## Main results

* `RootPairing.baseChangeHom_affineCoreflection`: the base change of an affine reflection.
* `RootPairing.root'_baseChange_apply_eq_add`: the values of the roots on the image of a point under
  the base change of an affine map.
* `RootPairing.affineWeylGroup_baseChange`: the affine Weyl group of the extension is the image of
  the affine Weyl group.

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
theorem baseChangeHom_affineCoreflection (i : ι) (c : R) :
    AffineEquiv.baseChangeHom S (P.affineCoreflection i c) =
      (P.baseChange S).affineCoreflection i (algebraMap R S c) := by
  refine AffineEquiv.toAffineMap_injective (AffineMap.ext_one_tmul fun x ↦ ?_)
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

/-- **The affine Weyl group of the extension** is the image of the affine Weyl group under base
change. -/
theorem affineWeylGroup_baseChange :
    (P.baseChange S).affineWeylGroup = P.affineWeylGroup.map (AffineEquiv.baseChangeHom S) := by
  rw [affineWeylGroup_def, affineWeylGroup_def, MonoidHom.map_closure, ← range_comp]
  exact congrArg (fun s ↦ Subgroup.closure (range s)) (funext fun p ↦ by simp)

end RootPairing
