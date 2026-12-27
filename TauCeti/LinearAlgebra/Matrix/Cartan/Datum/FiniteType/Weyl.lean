/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Invariant
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# The Weyl group of a Cartan datum of finite type and of its root pairing

Let `D` be a Cartan datum of finite type, with weight lattice `X`, coweight lattice `Y` and Weyl
group `W ⊆ GL(Y)` (`TauCeti.CartanDatum.weylGroup`), a Coxeter group on the simple reflections
`sᵢ` that also acts on `X` (`TauCeti.CartanDatum.weightAction`). This file identifies `W` with the
Weyl group of the root pairing of `D` (`TauCeti.CartanDatum.IsFiniteType.toRootPairing`),
compatibly with the simple reflections, the lengths, and the actions on `X` and `Y`.

The two Coxeter matrices agree, because `sᵢ sⱼ` has the same order on `X` in both groups. The
identification is the homomorphism `CoxeterSystem.parabolicHom` along the bijection of `ι` with the
base of the root pairing.

## Main definitions

* `TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv`: the identification of the two Weyl groups.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv_smul` and
  `TauCeti.CartanDatum.IsFiniteType.coweightEquiv_symm_weylGroupEquiv`: it is compatible with the
  actions on `X` and on `Y`.
* `TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv_simple`: it matches the simple reflections.
* `TauCeti.CartanDatum.IsFiniteType.length_weylGroupEquiv`: it preserves the length.
* `TauCeti.CartanDatum.IsFiniteType.length_eq_ncard_inversions`: the length of `w` is the number of
  positive roots that `w` makes negative.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 (root data and their Weyl groups).
-/

public noncomputable section

open RootPairing

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The simple roots of the base, indexed by `ι`. -/
local notation "σ" => CartanMatrix.Realisation.rootPairingBaseEquiv (toRealisation hD)

/-- The Coxeter matrices of the datum and of the base of its root pairing agree. -/
private theorem coxeterMatrix_eq (i j : ι) : D.coxeterMatrix i j =
    coxeterMatrixOfBase hD.toRootPairing hD.base (σ i) (σ j) := by
  rw [← D.weylCoxeterSystem.orderOf_simple_mul_simple,
    ← (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).orderOf_simple_mul_simple,
    ← orderOf_injective D.weightAction D.weightAction_injective]
  simp only [map_mul, weightAction_weylCoxeterSystem_simple, TauCeti.weylCoxeterSystem_simple,
    weylGroup.orderOf_ofIdx_mul_ofIdx, coe_rootPairingBaseEquiv, toRootPairing_reflection_baseIdx]

/-- **The Weyl group of a datum of finite type is that of its root pairing**, compatibly with the
actions on `X` (`TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv_smul`) and on `Y`
(`TauCeti.CartanDatum.IsFiniteType.coweightEquiv_symm_weylGroupEquiv`). -/
def weylGroupEquiv : D.weylGroup ≃* hD.toRootPairing.weylGroup :=
  MulEquiv.ofBijective (D.weylCoxeterSystem.parabolicHom
    (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base) hD.coxeterMatrix_eq)
    ⟨D.weylCoxeterSystem.parabolicHom_injective hD.coxeterMatrix_eq, by
      rw [← MonoidHom.range_eq_top, CoxeterSystem.range_parabolicHom, (σ).surjective.range_eq,
        CoxeterSystem.parabolic_univ]⟩

/-- The identification of the two Weyl groups matches their simple reflections. -/
theorem weylGroupEquiv_simple (i : ι) : hD.weylGroupEquiv (D.weylCoxeterSystem.simple i) =
    weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) :=
  (D.weylCoxeterSystem.parabolicHom_simple hD.coxeterMatrix_eq i).trans <| by
    rw [TauCeti.weylCoxeterSystem_simple, coe_rootPairingBaseEquiv]

/-- The identification of the two Weyl groups sends the simple reflection `sᵢ` of `Y` to that of the
root pairing. -/
@[simp]
theorem weylGroupEquiv_mk_coreflection (i : ι) (h : D.coreflection i ∈ D.weylGroup) :
    hD.weylGroupEquiv ⟨D.coreflection i, h⟩ =
      weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) := by
  rw [← hD.weylGroupEquiv_simple i, weylCoxeterSystem_simple]

/-- The identification of the two Weyl groups is compatible with their actions on `X`. -/
@[simp]
theorem weylGroupEquiv_smul (w : D.weylGroup) (x : X) :
    hD.weylGroupEquiv w • x = D.weightAction w x := by
  induction w using D.weylCoxeterSystem.simple_induction generalizing x with
  | simple i =>
    simp only [weylGroupEquiv_simple, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      toRootPairing_reflection_baseIdx, weightAction_weylCoxeterSystem_simple]
  | one => simp only [map_one, one_smul, one_apply_eq_self]
  | mul u v hu hv => simp only [map_mul, mul_smul, mul_apply_eq_comp, hu, hv]

/-- The identification of the two Weyl groups is compatible with their actions on `Y`. An
automorphism `g` of a root pairing acts on `Y` by the inverse of the map `g.coweightEquiv`, which is
contravariant in `g`. -/
@[simp]
theorem coweightEquiv_symm_weylGroupEquiv (w : D.weylGroup) :
    (hD.weylGroupEquiv w : hD.toRootPairing.Aut).coweightEquiv.symm = (w : Y ≃ₗ[ℤ] Y) := by
  refine LinearEquiv.ext fun y ↦ ?_
  refine (LinearMap.IsPerfPair.bijective_right D.pairing).injective (LinearMap.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := (D.weightAction w).surjective x
  have h := RootPairing.Equiv.toLinearMap_weightEquiv
    (hD.weylGroupEquiv w : hD.toRootPairing.Aut) x
    ((hD.weylGroupEquiv w : hD.toRootPairing.Aut).coweightEquiv.symm y)
  rw [LinearEquiv.apply_symm_apply, CartanMatrix.Realisation.toRootPairing_toLinearMap,
    toRealisation_pairing] at h
  rw [LinearMap.flip_apply, LinearMap.flip_apply, D.pairing_weightAction, ← weylGroupEquiv_smul,
    Subgroup.smul_def, ← RootPairing.Equiv.weightHom_apply_eq_smul,
    RootPairing.Equiv.weightHom_apply]
  exact h

/-- The identification of the two Weyl groups preserves the length. -/
theorem length_weylGroupEquiv (w : D.weylGroup) :
    (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).length (hD.weylGroupEquiv w) =
      D.weylCoxeterSystem.length w :=
  D.weylCoxeterSystem.length_parabolicHom hD.coxeterMatrix_eq w

/-- **Length equals inversions**: the length of `w` in the simple reflections of the datum is the
number of positive roots that `w` makes negative. -/
theorem length_eq_ncard_inversions (w : D.weylGroup) :
    D.weylCoxeterSystem.length w =
      (inversions hD.toRootPairing hD.base (hD.weylGroupEquiv w)).ncard := by
  rw [← hD.length_weylGroupEquiv, length_weylCoxeterSystem_eq]

open AddMonoidAlgebra in
/-- Specializing a Weyl-invariant character along a coweight depends only on its Weyl orbit. -/
theorem mapDomain_pairing_weylGroup {f : AddMonoidAlgebra ℤ X}
    (hf : IsWeylInvariant hD.toRootPairing f) (w : D.weylGroup) (y : Y) :
    mapDomain (D.pairing.flip ((w : Y ≃ₗ[ℤ] Y) y)) f = mapDomain (D.pairing.flip y) f := by
  have hw := FixedPoints.mem_subring.mp hf (hD.weylGroupEquiv w)
  rw [comapSMul_eq_mapDomain] at hw
  conv_lhs => rw [← hw, mapDomain_mapDomain]
  refine congrArg (mapDomain · f) (funext fun x => ?_)
  rw [Function.comp_apply, hD.weylGroupEquiv_smul, LinearMap.flip_apply,
    D.pairing_weightAction, LinearMap.flip_apply]

end TauCeti.CartanDatum.IsFiniteType
