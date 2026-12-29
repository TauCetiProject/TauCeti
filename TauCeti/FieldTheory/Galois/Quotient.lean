/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.KrullTopology

/-!
# The Galois group of a normal subextension as a quotient

Let `E/F` be a normal extension and `M` an intermediate field normal over `F`. Restriction of
automorphisms is a surjection `Gal(E/F) → Gal(M/F)` whose kernel is the fixing subgroup of `M`, so
it descends to an isomorphism of groups

```
Gal(E/F) ⧸ M.fixingSubgroup ≃ Gal(M/F).
```

This file proves that the isomorphism is one of **topological** groups, for the quotient topology
on the left and the Krull topology on the right: `TauCeti.quotientFixingSubgroupEquiv` is an
isomorphism of topological groups for any normal `E/F` and any intermediate field `M` normal over
`F`, with no separability assumed anywhere. So the quotient of `Gal(E/F)` cut out by a normal
subextension and the Galois group of that subextension are interchangeable, topology included:
a quotient of `Gal(E/F)` is compact, profinite, or finite exactly when `Gal(M/F)` is. Its reading
at an algebraic closure, comparing a quotient of `Field.absoluteGaloisGroup K` with `Gal(M/K)`, is
in `TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient`. The quotient-map statement also holds
for restriction along any embedding of a normal extension into another normal extension over the
same base field.

Normality of `M/F` alone makes `M.fixingSubgroup` a normal subgroup of `Gal(E/F)`, since it is the
kernel of restriction (`IntermediateField.fixingSubgroup_normal`, in
`TauCeti.FieldTheory.Galois.Restriction`); Mathlib's `IsGalois.fixingSubgroup_normal_of_isGalois`
asks in addition that `E/F` and `M/F` be separable, which an algebraic closure in positive
characteristic need not be.
The same separability is what keeps `InfiniteGalois.normalAutEquivQuotient`, which identifies the
quotient of `Gal(E/F)` by a closed normal subgroup with the Galois group of its fixed field, from
covering an algebraic closure; that identification is also one of abstract groups only.

## Main results

* `TauCeti.quotientFixingSubgroupEquiv`: the isomorphism of topological groups
  `Gal(E/F) ⧸ M.fixingSubgroup ≃ₜ* Gal(M/F)`, for `E/F` and `M/F` normal.
* `TauCeti.isOpenMap_restrictNormalHom`, `TauCeti.isQuotientMap_restrictNormalHom`: restriction
  `Gal(E/F) → Gal(M/F)` is an open quotient map.
* `IsGalois.fieldRange_toAlgHom_iff`: an extension `E/M` is Galois exactly when `E` is Galois over
  the image of `M`.
* `AlgHom.restrictNormalContinuousMonoidHom`: restriction along an embedding of a normal extension
  into any extension of `F`, as a continuous homomorphism for the Krull topologies.
* `AlgHom.isQuotientMap_restrictNormalHom`: restriction along an embedding of normal
  extensions over `F` is a quotient map for the Krull topologies.
-/

public section

noncomputable section

namespace TauCeti

variable (F E : Type*) [Field F] [Field E] [Algebra F E] (M : IntermediateField F E) [Normal F M]
  [Normal F E]

-- The multiplicative equivalence is named so that the structure field of
-- `quotientFixingSubgroupEquiv` and the continuity proof below refer to one and the same term
-- rather than to two separately built copies identified by definitional unfolding.
/-- Restriction to a normal intermediate field, descended to the quotient by its fixing subgroup:
the underlying multiplicative equivalence of `quotientFixingSubgroupEquiv`. -/
private def quotientFixingSubgroupMulEquiv :
    Gal(E/F) ⧸ M.fixingSubgroup ≃* Gal(↥M/F) :=
  QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective E)
    M.restrictNormalHom_ker.symm

private theorem continuous_quotientFixingSubgroupMulEquiv :
    Continuous (quotientFixingSubgroupMulEquiv F E M) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (InfiniteGalois.restrictNormalHom_continuous M)

/-- **The Galois group of a normal subextension is a quotient of the Galois group**, as a
topological group: for `E/F` and `M/F` normal, restriction induces an isomorphism
`Gal(E/F) ⧸ M.fixingSubgroup ≃ₜ* Gal(M/F)`. -/
def quotientFixingSubgroupEquiv : Gal(E/F) ⧸ M.fixingSubgroup ≃ₜ* Gal(↥M/F) where
  __ := quotientFixingSubgroupMulEquiv F E M
  __ := Continuous.homeoOfEquivCompactToT2 (f := (quotientFixingSubgroupMulEquiv F E M).toEquiv)
    (continuous_quotientFixingSubgroupMulEquiv F E M)

variable {F E M}

/-- The isomorphism `quotientFixingSubgroupEquiv` sends the class of `σ` to its restriction, which
is what identifies it with the map Mathlib's API is about; its value at a point of `M` is then
`AlgEquiv.restrictNormalHom_apply`, namely `σ` evaluated there. -/
@[simp]
theorem quotientFixingSubgroupEquiv_mk (σ : Gal(E/F)) :
    quotientFixingSubgroupEquiv F E M (σ : Gal(E/F) ⧸ M.fixingSubgroup) =
      AlgEquiv.restrictNormalHom M σ :=
  (rfl)

/-- The inverse of the isomorphism sends the restriction of `σ` back to the class of `σ`; with
`AlgEquiv.restrictNormalHom_surjective` this computes it on every element. -/
@[simp]
theorem quotientFixingSubgroupEquiv_symm_restrictNormalHom (σ : Gal(E/F)) :
    (quotientFixingSubgroupEquiv F E M).symm (AlgEquiv.restrictNormalHom M σ) =
      (σ : Gal(E/F) ⧸ M.fixingSubgroup) := by
  rw [← quotientFixingSubgroupEquiv_mk σ, ContinuousMulEquiv.symm_apply_apply]

variable (M)

/-- **Restriction to a normal intermediate field is an open map** `Gal(E/F) → Gal(M/F)`: it is the
quotient map onto `Gal(E/F) ⧸ M.fixingSubgroup` followed by `quotientFixingSubgroupEquiv`. -/
theorem isOpenMap_restrictNormalHom :
    IsOpenMap (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) := by
  have h : ⇑(AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) =
      quotientFixingSubgroupEquiv F E M ∘ ((↑) : Gal(E/F) → Gal(E/F) ⧸ M.fixingSubgroup) :=
    funext fun σ ↦ (quotientFixingSubgroupEquiv_mk σ).symm
  rw [h]
  exact (quotientFixingSubgroupEquiv F E M).toHomeomorph.isOpenMap.comp
    QuotientGroup.isOpenMap_coe

/-- **Restriction to a normal intermediate field is a quotient map**: `Gal(M/F)` carries the
quotient topology of `Gal(E/F)`. -/
theorem isQuotientMap_restrictNormalHom :
    Topology.IsQuotientMap (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) :=
  (isOpenMap_restrictNormalHom M).isQuotientMap (InfiniteGalois.restrictNormalHom_continuous M)
    (AlgEquiv.restrictNormalHom_surjective E)

end TauCeti

/-- An extension `E/M` is Galois exactly when `E` is Galois over the image of `M`. -/
theorem IsGalois.fieldRange_toAlgHom_iff {F M E : Type*} [Field F] [Field M] [Field E]
    [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E] :
    IsGalois (IsScalarTower.toAlgHom F M E).fieldRange E ↔ IsGalois M E := by
  let e := (IsScalarTower.toAlgHom F M E).equivFieldRange
  have he (x : M) : (e x : E) = algebraMap M E x := AlgHom.equivFieldRange_apply_coe _ x
  exact ⟨fun _ ↦ .of_equiv_equiv (f := e.symm.toRingEquiv) (g := .refl E) <| RingHom.ext fun x ↦ by
    simp [← he], fun _ ↦ .of_equiv_equiv (f := e.toRingEquiv) (g := .refl E) <| RingHom.ext he⟩

section RestrictAlong

variable {F M E : Type*} [Field F] [Field M] [Field E] [Algebra F M] [Algebra F E] [Normal F M]

/-- **Restriction along an embedding of a normal extension is continuous** for the Krull
topologies. The larger extension `E/F` need not be normal or algebraic. -/
theorem AlgHom.continuous_restrictNormalHom (f : M →ₐ[F] E) :
    Continuous f.restrictNormalHom := by
  have h : ⇑f.restrictNormalHom = f.equivFieldRange.symm.autCongrContinuousMulEquiv ∘
      AlgEquiv.restrictNormalHom f.fieldRange := by
    funext σ
    apply f.restrictNormalHom_eq_iff.mpr
    intro x
    simpa only [Function.comp_apply, AlgEquiv.autCongrContinuousMulEquiv_apply,
      AlgEquiv.autCongr_apply, AlgEquiv.symm_symm, AlgEquiv.trans_apply,
      ← AlgHom.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply] using
      (AlgEquiv.restrictNormalHom_apply f.fieldRange σ (f.equivFieldRange x)).symm
  rw [h]
  exact f.equivFieldRange.symm.autCongrContinuousMulEquiv.continuous.comp
    (InfiniteGalois.restrictNormalHom_continuous f.fieldRange)

/-- Restriction of automorphisms along an embedding `f : M →ₐ[F] E` of a normal extension `M/F`, as
a continuous homomorphism for the Krull topologies. It is `AlgHom.restrictNormalHom` with its
continuity recorded. -/
def AlgHom.restrictNormalContinuousMonoidHom (f : M →ₐ[F] E) : Gal(E/F) →ₜ* Gal(M/F) where
  toMonoidHom := f.restrictNormalHom
  continuous_toFun := f.continuous_restrictNormalHom

/-- The function underlying `f.restrictNormalContinuousMonoidHom` is `f.restrictNormalHom`. -/
@[simp]
theorem AlgHom.coe_restrictNormalContinuousMonoidHom (f : M →ₐ[F] E) :
    ⇑f.restrictNormalContinuousMonoidHom = f.restrictNormalHom :=
  (rfl)

/-- The homomorphism underlying `f.restrictNormalContinuousMonoidHom` is `f.restrictNormalHom`. -/
@[simp]
theorem AlgHom.toMonoidHom_restrictNormalContinuousMonoidHom (f : M →ₐ[F] E) :
    (f.restrictNormalContinuousMonoidHom : Gal(E/F) →* Gal(M/F)) = f.restrictNormalHom :=
  (rfl)

/-- Restricting along an embedding of a normal extension induces the quotient Krull topology
on its Galois group. -/
theorem AlgHom.isQuotientMap_restrictNormalHom [Normal F E] (f : M →ₐ[F] E) :
    Topology.IsQuotientMap f.restrictNormalHom :=
  .of_surjective_continuous f.restrictNormalHom_surjective f.continuous_restrictNormalHom

end RestrictAlong
