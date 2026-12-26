/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Algebra.Equiv

/-!
# Automorphisms acting on the ring of integers

A ring automorphism of a field restricts to its ring of integers, because it preserves
integrality. This file records how that restricted action relates to the ambient one: the
structure map `𝓞 K → K` is equivariant, carrying `σ • z` to `σ` applied to the image of `z`.
It also records that restriction to a normal subfield commutes with the map between the two
rings of integers, and that `Gal(F/K)` acts on the units of `𝓞 F`. That this action commutes
with the `𝓞 K`-scalar action on `F` and on `𝓞 F` is Mathlib's, from
`Mathlib.NumberTheory.NumberField.Basic`.

`𝓞 K` is the integral closure of `ℤ`, and any ring automorphism of `K` preserves `ℤ`-integrality,
so the base ring `R` over which `σ` is linear is irrelevant to both statement and proof; it is a
free parameter, specialized to `ℚ` by the callers. Nothing here needs `K` to be finite-dimensional
either, so `[NumberField K]` is not assumed.

This is the `AlgEquiv` specialization of Mathlib's `integralClosure.coe_smul`, which is stated
for an arbitrary `[Group G] [MulSemiringAction G K]` and therefore cannot phrase the right-hand
side as function application. Callers want exactly that applied form, so the specialization is
recorded once here rather than reconstructed at each use site.

## Main results

* `NumberField.algebraMap_smul_eq_apply`: `algebraMap (𝓞 K) K (σ • z) = σ (algebraMap (𝓞 K) K z)`.
* `NumberField.RingOfIntegers.int_smulCommClass`: the action on `𝓞 K` commutes with multiplication
  by integers.
* `NumberField.smul_ideal_eq_map_mapRingEquiv`: `σ • I` is the image of the ideal `I` of `𝓞 K`
  under the restriction `RingOfIntegers.mapRingEquiv σ`.
* `NumberField.algebraMap_restrictNormal_smul`: mapping the action of a restricted automorphism
  into the top ring of integers gives the action of the original automorphism.
* `NumberField.RingOfIntegers.unitsMulDistribMulAction`: `Gal(F/K)` acts on the units
  `(𝓞 F)ˣ`.
* `NumberField.RingOfIntegers.toRingEquiv_mapAlgEquiv`: `mapAlgEquiv e` has underlying ring
  isomorphism `mapRingEquiv e`.
* `RingEquiv.mapRingEquiv_symm_algAutCongr_smul`: restriction to rings of integers intertwines
  the conjugation `RingEquiv.algAutCongr eK eL` of automorphisms along a commuting square of field
  isomorphisms `(eK, eL)`.
* `AlgEquiv.mapAlgEquiv_symm_autCongr_smul`: its special case of conjugation along an algebra
  equivalence, where the base isomorphism is the identity.
* `AlgEquiv.restrictScalars_smul_ringOfIntegers`: restricting scalars preserves the action
  on the ring of integers.
* `AlgEquiv.restrictScalars_smul_ideal`: `σ.restrictScalars R` acts on the ideals of `𝓞 L` as
  `σ` does.
* `Ideal.map_inertia_restrictScalarsHom`, `Ideal.map_stabilizer_restrictScalarsHom`:
  the upper groups in a tower are intersections with the subgroup fixing the middle field.
-/

public section

open scoped NumberField Pointwise

namespace NumberField

variable {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]

/-- **`algebraMap` intertwines the automorphism actions on `𝓞 K` and on `K`.** The action on the
ring of integers is the restriction of the action on `K` (`integralClosure.coe_smul`), so the
structure map sends `σ • z` to `σ` applied to the image of `z`.

Not named `algebraMap_smul`: that is Mathlib's unrelated `algebraMap R A r • m = r • m`. -/
@[simp] theorem algebraMap_smul_eq_apply (σ : K ≃ₐ[R] K) (z : 𝓞 K) :
    algebraMap (𝓞 K) K (σ • z) = σ (algebraMap (𝓞 K) K z) :=
  -- `integralClosure.coe_smul` proves this up to two definitional identifications:
  -- `RingOfIntegers.val` is an `abbrev` for `algebraMap`, and `AlgEquiv.smul_def` is `rfl`.
  haveI : SMulCommClass (K ≃ₐ[R] K) ℤ K := ⟨fun σ n x ↦ map_zsmul σ n x⟩
  integralClosure.coe_smul σ z

/-- The automorphisms of `K` act on `𝓞 K` by ring automorphisms, so their action commutes with
multiplication by integers. Instance search does not find this through
`AddGroup.int_smulCommClass'`. -/
instance RingOfIntegers.int_smulCommClass : SMulCommClass (K ≃ₐ[R] K) ℤ (𝓞 K) :=
  ⟨fun σ n x ↦ map_zsmul (MulSemiringAction.toRingHom (K ≃ₐ[R] K) (𝓞 K) σ) n x⟩

/-- **An automorphism acts on the ideals of `𝓞 K` by extension along its restriction.** The
pointwise action `σ • I` of `σ` on an ideal `I` of `𝓞 K` is the image of `I` under the restriction
`RingOfIntegers.mapRingEquiv σ` of `σ` to `𝓞 K`. -/
theorem smul_ideal_eq_map_mapRingEquiv (σ : K ≃ₐ[R] K) (I : Ideal (𝓞 K)) :
    σ • I = I.map (RingOfIntegers.mapRingEquiv (σ : K ≃+* K)) := by
  rw [Ideal.pointwise_smul_def]
  exact congrArg (Ideal.map · I) (RingHom.ext fun x ↦ RingOfIntegers.ext (by simp))

variable {M L : Type*} [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower K M L] [Normal K M]

/-- **Restriction of automorphisms commutes with the map between rings of integers.** If `M/K`
is normal inside `L`, then acting on `𝓞 M` by the restriction of `σ ∈ Gal(L/K)` and mapping to
`𝓞 L` agrees with first mapping and then acting by `σ`. -/
@[simp]
theorem algebraMap_restrictNormal_smul (σ : L ≃ₐ[K] L) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 L) (σ.restrictNormal M • x) =
      σ • algebraMap (𝓞 M) (𝓞 L) x := by
  ext
  -- Route both sides through `M`, where `AlgEquiv.restrictNormal_commutes` applies.
  simp [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 M) M L]

variable {F : Type*} [Field F] [Algebra K F]

variable (K F) in
/-- **The Galois action on the units of `𝓞 F`.** An automorphism of `F` over `K` acts on `𝓞 F`
by ring automorphisms, so it acts on the units `(𝓞 F)ˣ`, multiplicatively. Mathlib's
`Units.mulDistribMulActionRight` is not a global instance, since for a group acting on itself by
conjugation it would clash with `ConjAct`; here the acting group is the automorphism group, so
there is no such clash. -/
instance RingOfIntegers.unitsMulDistribMulAction : MulDistribMulAction (F ≃ₐ[K] F) (𝓞 F)ˣ :=
  Units.mulDistribMulActionRight

/-- **Restricting an algebra equivalence to rings of integers forgets to restricting the
underlying ring isomorphism.** Mathlib builds `RingOfIntegers.mapAlgEquiv e` and
`RingOfIntegers.mapRingEquiv e` separately; both restrict `e` to `𝓞 K`. -/
@[simp]
theorem RingOfIntegers.toRingEquiv_mapAlgEquiv {k L : Type*} [Field k] [Field L] [Algebra k K]
    [Algebra k L] (e : K ≃ₐ[k] L) :
    (RingOfIntegers.mapAlgEquiv e : 𝓞 K ≃+* 𝓞 L) = RingOfIntegers.mapRingEquiv (e : K ≃+* L) :=
  RingEquiv.ext fun _ ↦ rfl

end NumberField

namespace RingEquiv

variable {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
  [Field K'] [Field L'] [Algebra K' L']

/-- **Restriction to rings of integers intertwines semilinear conjugation of automorphisms.** For a
commuting square of field isomorphisms `(eK, eL)`, acting on `𝓞 L'` by the conjugate
`RingEquiv.algAutCongr eK eL he σ` and pulling back along `eL` is acting on `𝓞 L` by `σ`. -/
theorem mapRingEquiv_symm_algAutCongr_smul (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) (σ : L ≃ₐ[K] L)
    (x : 𝓞 L') :
    (NumberField.RingOfIntegers.mapRingEquiv eL).symm (algAutCongr eK eL he σ • x) =
      σ • (NumberField.RingOfIntegers.mapRingEquiv eL).symm x := by
  apply NumberField.RingOfIntegers.ext
  simp only [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply,
    algAutCongr_apply, symm_apply_apply]

end RingEquiv

namespace AlgEquiv

variable {R K L : Type*} [Field R] [Field K] [Field L] [Algebra R K] [Algebra R L]

/-- Restriction to rings of integers intertwines conjugation of automorphisms along an algebra
equivalence. This is `RingEquiv.mapRingEquiv_symm_algAutCongr_smul` with the identity as base
isomorphism. -/
theorem mapAlgEquiv_symm_autCongr_smul (e : K ≃ₐ[R] L) (σ : K ≃ₐ[R] K)
    (x : 𝓞 L) :
    (NumberField.RingOfIntegers.mapAlgEquiv e).symm (autCongr e σ • x) =
      σ • (NumberField.RingOfIntegers.mapAlgEquiv e).symm x := by
  have h := RingEquiv.mapRingEquiv_symm_algAutCongr_smul (RingEquiv.refl R) (e : K ≃+* L)
    (fun c ↦ by rw [RingEquiv.refl_apply]; exact e.commutes c) σ x
  rw [RingEquiv.algAutCongr_refl_toRingEquiv,
    ← NumberField.RingOfIntegers.toRingEquiv_mapAlgEquiv, AlgEquiv.toRingEquiv_symm,
    AlgEquiv.coe_toRingEquiv] at h
  exact h

end AlgEquiv

namespace AlgEquiv

variable {R K L : Type*} [CommSemiring R] [CommSemiring K] [Field L] [Algebra R K] [Algebra K L]
  [Algebra R L] [IsScalarTower R K L]

/-- Restricting scalars preserves the action on the ring of integers of the top field. -/
@[simp]
theorem restrictScalars_smul_ringOfIntegers (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    σ.restrictScalars R • x = σ • x := by
  apply NumberField.RingOfIntegers.ext
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply,
    AlgEquiv.restrictScalars_apply]

/-- **Restricting scalars does not change the action on ideals.** `σ.restrictScalars R` is `σ`
with its base ring changed, so it induces the same action on the ideals of `𝓞 L`. -/
@[simp]
theorem restrictScalars_smul_ideal (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) :
    σ.restrictScalars R • Q = σ • Q := by
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def]
  refine congrArg (Ideal.map · Q) (RingHom.ext fun x ↦ ?_)
  simpa only [MulSemiringAction.toRingHom_apply] using restrictScalars_smul_ringOfIntegers σ x

end AlgEquiv

namespace Ideal

open MulAction

variable {K M L : Type*} [CommSemiring K] [CommSemiring M] [Field L] [Algebra K M]
  [Algebra M L] [Algebra K L] [IsScalarTower K M L]

/-- The upper inertia group maps under scalar restriction onto the intersection of the original
inertia group with the subgroup fixing the image of the intermediate semiring. -/
theorem map_inertia_restrictScalarsHom (Q : Ideal (𝓞 L)) :
    (Q.inertia (L ≃ₐ[M] L)).map (AlgEquiv.restrictScalarsHom K) =
      Q.inertia (L ≃ₐ[K] L) ⊓ (AlgEquiv.restrictScalarsHom K :
        (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range := by
  rw [inf_comm, ← Subgroup.map_comap_eq]
  apply congrArg (Subgroup.map (AlgEquiv.restrictScalarsHom K))
  ext σ
  simp only [Subgroup.mem_comap, Ideal.mem_inertia, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_smul_ringOfIntegers]

/-- The upper decomposition group maps under scalar restriction onto the intersection of the
original decomposition group with the subgroup fixing the image of the intermediate semiring. -/
theorem map_stabilizer_restrictScalarsHom (Q : Ideal (𝓞 L)) :
    (stabilizer (L ≃ₐ[M] L) Q).map (AlgEquiv.restrictScalarsHom K) =
      stabilizer (L ≃ₐ[K] L) Q ⊓ (AlgEquiv.restrictScalarsHom K :
        (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range := by
  rw [inf_comm, ← Subgroup.map_comap_eq]
  apply congrArg (Subgroup.map (AlgEquiv.restrictScalarsHom K))
  ext σ
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_smul_ideal]

end Ideal
