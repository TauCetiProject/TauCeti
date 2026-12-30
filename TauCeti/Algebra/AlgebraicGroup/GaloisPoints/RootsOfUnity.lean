/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.RingTheory.RootsOfUnity.Action

/-!
# The Galois action on the points of `μ_n`

The coordinate Hopf algebra of the group scheme `μ_n` over a field `k` is the group algebra
`k[ℤ/n]`. This file identifies its group of points in an extension `L` of `k`, as a group with an
action of `Gal(L/k)`, with the group of `n`th roots of unity of `L`.

## Main definitions

* `TauCeti.GaloisPoints.rootsOfUnityEquiv`: the isomorphism `μ_n(L) ≃* rootsOfUnity n L`.
* `TauCeti.GaloisPoints.toUnits`: the inclusion `μ_n(L) →* Lˣ`.
* `TauCeti.GaloisPoints.toUnitsContinuous`: the same inclusion for any topology on `Lˣ`.

These maps are defined for a commutative semiring `k` and a commutative `k`-algebra `L`.

## Main results

* `TauCeti.GaloisPoints.range_toUnits` and `range_toUnitsContinuous`: both images are
  the units whose `n`th power is one.
* `TauCeti.GaloisPoints.isEmbedding_toUnitsContinuous`: the inclusion is an embedding for
  discrete `Lˣ`.

* `AlgEquiv.toUnitsContinuous_smul`: the continuous inclusion commutes with the Galois action.
* `AlgEquiv.rootsOfUnityEquiv_smul`: this isomorphism is Galois equivariant.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapter 12.
-/

public section

namespace TauCeti

namespace GaloisPoints

open Topology

variable (k L : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] (n : ℕ)

/-- The points of `μ_n` in `L`, with their Galois action, are the `n`th roots of unity of `L`. -/
noncomputable def rootsOfUnityEquiv :
    GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L ≃* rootsOfUnity n L :=
  (equiv k _ L).symm.trans (RootsOfUnityGroup.pointsMulEquiv n)

variable {k L n}

/-- The root of unity of a point is its value on the standard generator of `ℤ/n`. -/
@[simp]
theorem rootsOfUnityEquiv_apply
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    ((rootsOfUnityEquiv k L n x : Lˣ) : L) =
      ((equiv k _ L).symm x).ofConv (MonoidAlgebra.single (RootsOfUnityGroup.generator n) 1) := by
  rw [rootsOfUnityEquiv, MulEquiv.trans_apply, RootsOfUnityGroup.pointsMulEquiv_apply]

/-- The point of a root of unity `ζ` has the value `ζ` on the standard generator of `ℤ/n`. -/
@[simp]
theorem _root_.rootsOfUnity.equiv_symm_rootsOfUnityEquiv_symm_apply
    (ζ : rootsOfUnity n L) :
    ((equiv k _ L).symm ((rootsOfUnityEquiv k L n).symm ζ)).ofConv
      (MonoidAlgebra.single (RootsOfUnityGroup.generator n) 1) = ((ζ : Lˣ) : L) := by
  rw [← rootsOfUnityEquiv_apply, MulEquiv.apply_symm_apply]

/-- The identification of `μ_n(L)` with the roots of unity is Galois equivariant. -/
@[simp]
theorem _root_.AlgEquiv.rootsOfUnityEquiv_smul (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    rootsOfUnityEquiv k L n (σ • x) = σ • rootsOfUnityEquiv k L n x := by
  rw [rootsOfUnityEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, equiv_symm_smul,
    RootsOfUnityGroup.pointsMulEquiv_mapValue n σ.toAlgHom]
  exact Subtype.ext <| Units.ext <| by
    simp [restrictRootsOfUnity_coe_apply, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def]

/-- The inclusion of the points of `μ_n` into the units. -/
noncomputable def toUnits :
    GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →* Lˣ :=
  (rootsOfUnity n L).subtype.comp (rootsOfUnityEquiv k L n).toMonoidHom

/-- The inclusion sends a point to the underlying unit of its root of unity. -/
@[simp]
theorem toUnits_apply (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits x = (rootsOfUnityEquiv k L n x : Lˣ) :=
  (rfl)

/-- The image of the inclusion is the subgroup of `n`th roots of unity. -/
theorem range_toUnits :
    (toUnits (k := k) (L := L) (n := n)).range = rootsOfUnity n L := by
  rw [toUnits, MonoidHom.range_comp_of_surjective _ _ (rootsOfUnityEquiv k L n).surjective,
    Subgroup.range_subtype]

/-- The underlying unit determines the point. -/
theorem toUnits_injective :
    Function.Injective
      (toUnits : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →* Lˣ) :=
  Subtype.val_injective.comp (rootsOfUnityEquiv k L n).injective

/-- The inclusion of the points of `μ_n` in `L` into `Lˣ` as a continuous monoid homomorphism
for any topology on `Lˣ`. -/
noncomputable def toUnitsContinuous [TopologicalSpace Lˣ] :
    GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L →ₜ* Lˣ :=
  ⟨toUnits, continuous_of_discreteTopology⟩

/-- The continuous inclusion has the same values as the algebraic one. -/
@[simp]
theorem toUnitsContinuous_apply [TopologicalSpace Lˣ]
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnitsContinuous x = toUnits x := by
  simp only [toUnitsContinuous, ContinuousMonoidHom.coe_mk]

/-- The continuous inclusion has the same image as the algebraic one. -/
theorem range_toUnitsContinuous [TopologicalSpace Lˣ] :
    Set.range (toUnitsContinuous (k := k) (L := L) (n := n)) =
      (rootsOfUnity n L : Set Lˣ) := by
  rw [← range_toUnits (k := k), MonoidHom.coe_range]
  exact congrArg Set.range (funext toUnitsContinuous_apply)

/-- The inclusion into the discrete group of units is a topological embedding. -/
theorem isEmbedding_toUnitsContinuous [TopologicalSpace Lˣ] [DiscreteTopology Lˣ] :
    IsEmbedding (toUnitsContinuous (k := k) (L := L) (n := n)) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (f := toUnitsContinuous (k := k) (L := L) (n := n))
    continuous_of_discreteTopology (by
      intro x y h
      rw [toUnitsContinuous_apply, toUnitsContinuous_apply] at h
      exact toUnits_injective h) fun _ _ ↦ isClosed_discrete _).isEmbedding

/-- The inclusion commutes with the Galois action. -/
-- `toUnits_apply` already simplifies the left side.
theorem _root_.AlgEquiv.toUnits_smul (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits (σ • x) = σ • toUnits x := by
  rw [toUnits_apply, σ.rootsOfUnityEquiv_smul, rootsOfUnity.coe_smul, toUnits_apply]

/-- The continuous inclusion commutes with the Galois action for any topology on the units. -/
theorem _root_.AlgEquiv.toUnitsContinuous_smul [TopologicalSpace Lˣ] (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnitsContinuous (σ • x) = σ • toUnitsContinuous x := by
  rw [toUnitsContinuous_apply, toUnitsContinuous_apply, σ.toUnits_smul]

/-- The underlying unit of a point of `μ_n` has `n`th power one. -/
-- `toUnits_apply` already simplifies the left side.
theorem toUnits_pow_eq_one (x : GaloisPoints k (MonoidAlgebra k (Multiplicative (ZMod n))) L) :
    toUnits x ^ n = 1 :=
  (mem_rootsOfUnity n _).mp (rootsOfUnityEquiv k L n x).property

end GaloisPoints

end TauCeti
