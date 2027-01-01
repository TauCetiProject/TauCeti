/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.FieldTheory.IntermediateField.Isomorphic

/-!
# The absolute Galois group of an embedded extension as a fixing subgroup

Let `L/K` be a field extension and `σ : L →ₐ[K] Kˢ` a `K`-embedding of `L` into a separable
closure `Kˢ` of `K`. Through `σ`, the field `Kˢ` is a separable closure of `L` as well, so a chosen
identification `Lˢ ≃ Kˢ` over `L` carries the automorphisms of `Lˢ` over `L` onto the automorphisms
of `Kˢ` fixing `σ(L)` pointwise. This file constructs that identification and proves that it is an
isomorphism of **topological** groups

```text
G_L ≃ₜ* σ.fieldRange.fixingSubgroup ≤ G_K = AbsoluteGaloisGroup K
```

for the Krull topologies, for any extension `L/K` embedded in `Kˢ`; no finiteness is assumed.
Separability of `L/K` is a consequence of the existence of `σ` and is not assumed either.

The embedding is genuine data. Without one there is no homomorphism `G_L → G_K` induced by the
extension `L/K`, hence no realization of `G_L` as a subgroup of `G_K`, and two embeddings cut out
conjugate subgroups. When `L/K` is finite the fixing subgroup is open, and
`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension` packages it as the open subgroup
`galoisSubgroup K L σ` with the isomorphism read there, since the open subgroup is the object the
cohomological operations along `L/K` are indexed by.

## Main definitions

* `TauCeti.separableClosureRingEquiv K L σ`: a chosen ring isomorphism `Lˢ ≃+* Kˢ` extending `σ`.
* `TauCeti.algebraicClosureRingEquiv K L σ` extends this identification to algebraic closures.
* `TauCeti.absoluteGaloisGroupEquivFixingSubgroup K L σ`: the isomorphism of topological groups
  `G_L ≃ₜ* σ.fieldRange.fixingSubgroup` obtained by transport along that identification.
* `IntermediateField.absoluteGaloisGroupEquivFixingSubgroup`: for a separable
  intermediate field of `AlgebraicClosure K`, the fixing-subgroup model in
  `Field.absoluteGaloisGroup K`, using the comparison with the separable-closure model.
* `TauCeti.separableClosureAlgEquiv K L σ`: the inverse identification, as a `K`-algebra
  isomorphism `Kˢ ≃ₐ[K] Lˢ`.
* `IntermediateField.separableClosureAlgEquiv F` and
  `IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup F`: for an intermediate field `F` of
  `Kˢ / K`, the identification `Fˢ ≃ₐ[F] Kˢ` and the isomorphism of topological groups
  `F.fixingSubgroup ≃ₜ* G_F` along the inclusion of `F`.

## Main results

* `TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply`: the isomorphism conjugates by
  `separableClosureRingEquiv K L σ`, so it intertwines the actions of `G_L` on `Lˢ` and of `G_K`
  on `Kˢ`.
* `TauCeti.absoluteGaloisGroupMap_separableClosureAlgEquiv`: along the embedding
  `separableClosureAlgEquiv K L σ`, the map `G_L → G_K` of `TauCeti.absoluteGaloisGroupMap` is the
  isomorphism onto `σ.fieldRange.fixingSubgroup` followed by the inclusion.
* `AlgHom.range_absoluteGaloisGroupMap_eq_fixingSubgroup`: along every embedding `τ : Kˢ → Lˢ`
  with `τ ∘ σ` the inclusion of `L`, the image of `G_L → G_K` is `σ.fieldRange.fixingSubgroup`.
* `AlgHom.exists_range_absoluteGaloisGroupMap_le_of_isOpen`: an open subgroup of `G_K` that
  contains the image of `G_L`, for an arbitrary extension `L/K`, contains the image of `G_E` for a
  finite separable subextension `E` of `L/K`.
* `TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`: if a ring
  isomorphism `e : Lᵃˡᵍ ≃+* Kᵃˡᵍ` extends `σ`, conjugation by `e` agrees with the fixing-subgroup
  model up to conjugation by an element of `G_K` fixing `σ(L)`.
* `TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj`: so, when the
  embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible with `σ`, Mathlib's
  `Field.absoluteGaloisGroup.mapOfAlgebra K L`, which is conjugation by the inverse of
  `TauCeti.algebraicClosureAlgEquiv K L`, is the fixing-subgroup model conjugated by such an
  element.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VI §1 for the
  absolute Galois group at the separable closure.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-! ### The identification of separable closures -/

/-- **A chosen identification `Lˢ ≃+* Kˢ` extending `σ`.** Any two separable closures of `L` are
`L`-isomorphic, and `Kˢ` is one of them through `σ`; the `L`-linearity of the chosen isomorphism is
recorded by `separableClosureRingEquiv_algebraMap`. It is a ring isomorphism rather than an
`L`-algebra isomorphism because the `L`-algebra structure of `Kˢ` is not an instance. -/
def separableClosureRingEquiv : SeparableClosure L ≃+* SeparableClosure K :=
  letI : Algebra L (SeparableClosure K) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K L (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : IsSepClosure L (SeparableClosure K) := isSepClosure_tower_top K L _
  (IsSepClosure.equiv L (SeparableClosure L) (SeparableClosure K)).toRingEquiv

/-- The identification of separable closures restricts to `σ` on `L`. -/
@[simp]
theorem separableClosureRingEquiv_algebraMap (x : L) :
    separableClosureRingEquiv K L σ (algebraMap L (SeparableClosure L) x) = σ x :=
  letI : Algebra L (SeparableClosure K) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K L (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : IsSepClosure L (SeparableClosure K) := isSepClosure_tower_top K L _
  (IsSepClosure.equiv L (SeparableClosure L) (SeparableClosure K)).commutes x

/-- The inverse identification sends `σ x` back to `x`. -/
@[simp]
theorem separableClosureRingEquiv_symm_apply_eq_algebraMap (x : L) :
    (separableClosureRingEquiv K L σ).symm (σ x) = algebraMap L (SeparableClosure L) x := by
  rw [← separableClosureRingEquiv_algebraMap K L σ x, RingEquiv.symm_apply_apply]

/-- The identification of separable closures fixes the image of `K`. -/
@[simp]
theorem separableClosureRingEquiv_algebraMap_base (c : K) :
    separableClosureRingEquiv K L σ (algebraMap K (SeparableClosure L) c) =
      algebraMap K (SeparableClosure K) c := by
  rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), separableClosureRingEquiv_algebraMap,
    σ.commutes]

/-- The inverse identification fixes the image of `K`. -/
@[simp]
theorem separableClosureRingEquiv_symm_algebraMap_base (c : K) :
    (separableClosureRingEquiv K L σ).symm (algebraMap K (SeparableClosure K) c) =
      algebraMap K (SeparableClosure L) c := by
  rw [← separableClosureRingEquiv_algebraMap_base K L σ c, RingEquiv.symm_apply_apply]

/-! ### Extension to algebraic closures -/

section AlgebraicClosure

-- Over its separable closure a field's algebraic closure is still algebraically closed
-- and the extension is algebraic.
local instance (F : Type*) [Field F] :
    IsAlgClosure (SeparableClosure F) (AlgebraicClosure F) :=
  ⟨inferInstance, inferInstance⟩

/-- The identification of algebraic closures extending the chosen identification
of separable closures for σ. -/
def algebraicClosureRingEquiv : AlgebraicClosure L ≃+* AlgebraicClosure K :=
  IsAlgClosure.equivOfEquiv _ _ (separableClosureRingEquiv K L σ)

/-- Restriction to the separable closure recovers the original identification. -/
@[simp]
theorem algebraicClosureRingEquiv_coe (x : SeparableClosure L) :
    algebraicClosureRingEquiv K L σ x = separableClosureRingEquiv K L σ x := by
  rw [algebraicClosureRingEquiv, ← IntermediateField.algebraMap_apply _ x,
    IsAlgClosure.equivOfEquiv_algebraMap, IntermediateField.algebraMap_apply]

/-- The inverse identification also restricts to the separable closure. -/
@[simp]
theorem algebraicClosureRingEquiv_symm_coe (x : SeparableClosure K) :
    (algebraicClosureRingEquiv K L σ).symm x = (separableClosureRingEquiv K L σ).symm x := by
  rw [algebraicClosureRingEquiv, ← IntermediateField.algebraMap_apply _ x,
    IsAlgClosure.equivOfEquiv_symm_algebraMap, IntermediateField.algebraMap_apply]

/-- The identification extends the given embedding of L. -/
@[simp]
theorem algebraicClosureRingEquiv_algebraMap (x : L) :
    algebraicClosureRingEquiv K L σ (algebraMap L (AlgebraicClosure L) x) = σ x := by
  rw [IsScalarTower.algebraMap_apply L (SeparableClosure L) (AlgebraicClosure L),
    IntermediateField.algebraMap_apply, algebraicClosureRingEquiv_coe,
    separableClosureRingEquiv_algebraMap]

/-- The identification of algebraic closures fixes the image of K. -/
@[simp]
theorem algebraicClosureRingEquiv_algebraMap_base (c : K) :
    algebraicClosureRingEquiv K L σ (algebraMap K (AlgebraicClosure L) c) =
      algebraMap K (AlgebraicClosure K) c := by
  rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),
    algebraicClosureRingEquiv_algebraMap, σ.commutes, IntermediateField.coe_algebraMap_apply]

/-- The inverse identification fixes the image of K. -/
@[simp]
theorem algebraicClosureRingEquiv_symm_algebraMap_base (c : K) :
    (algebraicClosureRingEquiv K L σ).symm (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure L) c := by
  rw [← algebraicClosureRingEquiv_algebraMap_base K L σ c, RingEquiv.symm_apply_apply]

/-- The extension is unique because the remaining field extension is purely inseparable. -/
theorem algebraicClosureRingEquiv_unique (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : SeparableClosure L, e x = separableClosureRingEquiv K L σ x) :
    e = algebraicClosureRingEquiv K L σ := by
  have h : e.toRingHom = (algebraicClosureRingEquiv K L σ).toRingHom := by
    refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L)
      (AlgebraicClosure L) (AlgebraicClosure K) (RingHom.ext fun y ↦ ?_)
    simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom, IntermediateField.algebraMap_apply,
      algebraicClosureRingEquiv_coe] using he y
  exact RingEquiv.ext fun x ↦ DFunLike.congr_fun h x

end AlgebraicClosure

/-! ### The isomorphism with the fixing subgroup of the image of `L` -/

/-- The underlying group isomorphism of `absoluteGaloisGroupEquivFixingSubgroup`: conjugate an
automorphism of `Lˢ` by the identification `separableClosureRingEquiv K L σ`.

It is named so that the structure field and the continuity proofs below refer to one and the same
term rather than to separately built copies identified by definitional unfolding. -/
private def fixingSubgroupMulEquiv : AbsoluteGaloisGroup L ≃* ↥σ.fieldRange.fixingSubgroup where
  toFun g :=
    ⟨AlgEquiv.ofCommutes (R := K)
      (e := (separableClosureRingEquiv K L σ).symm.trans
        (g.toRingEquiv.trans (separableClosureRingEquiv K L σ)))
      fun c ↦ by
        simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
          separableClosureRingEquiv_symm_algebraMap_base]
        rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply, separableClosureRingEquiv_algebraMap_base], by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨x, rfl⟩
        simp⟩
  invFun h :=
    AlgEquiv.ofCommutes (R := L)
      (e := (separableClosureRingEquiv K L σ).trans
        ((h : AbsoluteGaloisGroup K).toRingEquiv.trans (separableClosureRingEquiv K L σ).symm))
      fun x ↦ by
        have hx : (h : AbsoluteGaloisGroup K) (σ x) = σ x :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.property (σ x) ⟨x, rfl⟩
        simp [hx]
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g g' := by ext x; simp

private theorem fixingSubgroupMulEquiv_apply (g : AbsoluteGaloisGroup L) (y : SeparableClosure K) :
    (fixingSubgroupMulEquiv K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  (rfl)

/-- The forward map of `fixingSubgroupMulEquiv` is continuous for the Krull topologies: an
automorphism of `Kˢ` fixing a finite subextension `M = K(t)` of `Kˢ` is the image of every
automorphism of `Lˢ` fixing the finite subextension `L(e⁻¹ t)`, where `e` is the identification of
separable closures. -/
private theorem continuous_fixingSubgroupMulEquiv : Continuous (fixingSubgroupMulEquiv K L σ) := by
  refine Continuous.subtype_mk (continuous_of_continuousAt_one
    (σ.fieldRange.fixingSubgroup.subtype.comp (fixingSubgroupMulEquiv K L σ).toMonoidHom)
    (continuousAt_def.mpr fun N hN ↦ ?_)) _
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  -- `M` is generated over `K` by a finite set `t`.
  have hfg : Algebra.EssFiniteType K M := inferInstance
  rw [essFiniteType_iff, fg_def] at hfg
  obtain ⟨t, ht, rfl⟩ := hfg
  rw [krullTopology_mem_nhds_one_iff]
  have := (ht.image (separableClosureRingEquiv K L σ).symm).to_subtype
  refine ⟨adjoin L ((separableClosureRingEquiv K L σ).symm '' t),
    finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y, fun g hg ↦ hMN ?_⟩
  -- The image of `g` fixes `t`, hence all of `K(t)`.
  have hfix : ∀ y ∈ t, (fixingSubgroupMulEquiv K L σ g : AbsoluteGaloisGroup K) y = y := by
    intro y hy
    have hgy : g ((separableClosureRingEquiv K L σ).symm y) =
        (separableClosureRingEquiv K L σ).symm y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ (subset_adjoin L _ ⟨y, hy, rfl⟩)
    rw [fixingSubgroupMulEquiv_apply, hgy, RingEquiv.apply_symm_apply]
  refine (le_fixedField_iff_le_fixingSubgroup (K := adjoin K t)
    (H := fixingSubgroup (AbsoluteGaloisGroup K) t)).mp ?_ fun y ↦ ?_
  · exact adjoin_le_iff.mpr fun y hy ↦ (mem_fixedField_iff
      (H := fixingSubgroup (AbsoluteGaloisGroup K) t) y).mpr fun f hf ↦ hf ⟨y, hy⟩
  · exact hfix y y.property

/-- **The absolute Galois group of `L` is the subgroup of `G_K` fixing `σ(L)` pointwise**, as
topological groups: conjugation by the identification `separableClosureRingEquiv K L σ` of separable
closures is an isomorphism `G_L ≃ₜ* σ.fieldRange.fixingSubgroup` for the Krull topologies, for any
extension `L/K` embedded in `Kˢ`. For a finite `L/K` this subgroup is open, and the isomorphism is
`galoisSubgroupEquiv K L σ`. -/
def absoluteGaloisGroupEquivFixingSubgroup :
    AbsoluteGaloisGroup L ≃ₜ* ↥σ.fieldRange.fixingSubgroup where
  __ := fixingSubgroupMulEquiv K L σ
  continuous_toFun := continuous_fixingSubgroupMulEquiv K L σ
  -- Continuity of the inverse comes for free: `G_L` is compact and the subgroup is Hausdorff.
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2 (f := (fixingSubgroupMulEquiv K L σ).toEquiv)
      (continuous_fixingSubgroupMulEquiv K L σ)).symm.continuous

/-- `absoluteGaloisGroupEquivFixingSubgroup K L σ` conjugates by the identification of separable
closures. -/
@[simp]
theorem absoluteGaloisGroupEquivFixingSubgroup_apply (g : AbsoluteGaloisGroup L)
    (y : SeparableClosure K) :
    (absoluteGaloisGroupEquivFixingSubgroup K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  fixingSubgroupMulEquiv_apply K L σ g y

/-- The inverse of `absoluteGaloisGroupEquivFixingSubgroup K L σ` conjugates back by the
identification of separable closures. -/
@[simp]
theorem absoluteGaloisGroupEquivFixingSubgroup_symm_apply (h : ↥σ.fieldRange.fixingSubgroup)
    (x : SeparableClosure L) :
    (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm h x =
      (separableClosureRingEquiv K L σ).symm
        ((h : AbsoluteGaloisGroup K) (separableClosureRingEquiv K L σ x)) := by
  conv_rhs => rw [← (absoluteGaloisGroupEquivFixingSubgroup K L σ).apply_symm_apply h]
  rw [absoluteGaloisGroupEquivFixingSubgroup_apply, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]

/-! ### Conjugation by an isomorphism of algebraic closures -/

/-- **The fixing-subgroup model is conjugation by any extension of the embedding, up to an inner
automorphism fixing `σ(L)`.** Let `e : AlgebraicClosure L ≃+* AlgebraicClosure K` be a ring
isomorphism of algebraic closures that extends `σ : L →ₐ[K] Kˢ`. There is `γ` in the subgroup of
`G_K` fixing `σ(L)` such that, whenever `τ' ∈ G_K` corresponds to `τ ∈ G_L` under `e` (that is,
`e ∘ τ = τ' ∘ e`), the image of `τ` under `absoluteGaloisGroupEquivFixingSubgroup K L σ` is
`γ * τ' * γ⁻¹`, read on separable closures. No finiteness of `L/K` is needed. The element `γ` is
the automorphism of `Kˢ` carrying the restriction of `e` to the separable closures to
`separableClosureRingEquiv K L σ`; both restrict to `σ` on `L`, so `γ` fixes `σ(L)`. -/
theorem exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj
    (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : L, e (algebraMap L (AlgebraicClosure L) x) = σ x) :
    ∃ γ ∈ σ.fieldRange.fixingSubgroup, ∀ (τ : Field.absoluteGaloisGroup L)
      (τ' : Field.absoluteGaloisGroup K), (∀ y, e (τ.toRingEquiv y) = τ'.toRingEquiv (e y)) →
        (absoluteGaloisGroupEquivFixingSubgroup K L σ (absoluteGaloisGroupRestrictEquiv L τ) :
          AbsoluteGaloisGroup K) = γ * absoluteGaloisGroupRestrictEquiv K τ' * γ⁻¹ := by
  -- Through `σ`, `e` is an `L`-algebra isomorphism, and `L/K` is separable, so `e` matches the
  -- separable closures of `L` and of `K`.
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  let _ : Algebra L (AlgebraicClosure K) :=
    ((separableClosure K (AlgebraicClosure K)).val.toRingHom.comp σ.toRingHom).toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      simp [RingHom.algebraMap_toAlgebra]
  let eL : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K := AlgEquiv.ofCommutes (e := e) he
  have hmem (y : AlgebraicClosure L) : e y ∈ separableClosure K (AlgebraicClosure K) ↔
      y ∈ separableClosure L (AlgebraicClosure L) := by
    rw [← map_mem_separableClosure_iff (eL : AlgebraicClosure L →ₐ[L] AlgebraicClosure K),
      separableClosure.eq_restrictScalars_of_isSeparable K L, IntermediateField.mem_restrictScalars]
    -- `eL` is `e` as a function.
    exact Iff.rfl
  let eS : SeparableClosure L ≃+* SeparableClosure K :=
    { toFun := fun y ↦ ⟨e y, (hmem y).2 y.property⟩
      invFun := fun z ↦ ⟨e.symm z, (hmem _).1 (by simp)⟩
      left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e (a : AlgebraicClosure L) b)
      map_add' := fun a b ↦ Subtype.ext (map_add e (a : AlgebraicClosure L) b) }
  have heS (y : SeparableClosure L) : (eS y : AlgebraicClosure K) = e y := rfl
  -- `eS` restricts to `σ` on `L`.
  have heσ (x : L) : eS (algebraMap L (SeparableClosure L) x) = σ x :=
    Subtype.ext <| by rw [heS, IntermediateField.coe_algebraMap_apply, he]
  let s := separableClosureRingEquiv K L σ
  -- `g = s ∘ eS⁻¹` fixes `K`, so it is an element of `G_K`.
  let g : AbsoluteGaloisGroup K := AlgEquiv.ofCommutes (e := eS.symm.trans s) fun c ↦ by
    have hc : eS (algebraMap K (SeparableClosure L) c) = algebraMap K (SeparableClosure K) c := by
      rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), heσ, σ.commutes]
    rw [RingEquiv.trans_apply, eS.symm_apply_eq.2 hc.symm,
      separableClosureRingEquiv_algebraMap_base]
  have hg (w : SeparableClosure L) : g (eS w) = s w := by simp [g]
  refine ⟨g, (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun y hy ↦ ?_, fun τ τ' hτ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact (congrArg g (heσ x).symm).trans
      ((hg _).trans (separableClosureRingEquiv_algebraMap K L σ x))
  refine AlgEquiv.ext fun y ↦ ?_
  obtain ⟨w, rfl⟩ := s.surjective y
  have hg' : g⁻¹ (s w) = eS w := by rw [← hg, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have hτ' : absoluteGaloisGroupRestrictEquiv K τ' (eS w) =
      eS (absoluteGaloisGroupRestrictEquiv L τ w) :=
    Subtype.ext <| (coe_absoluteGaloisGroupRestrictEquiv_apply K τ' (eS w)).trans <|
      (hτ w).symm.trans (congrArg e (coe_absoluteGaloisGroupRestrictEquiv_apply L τ w).symm)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg', hτ', hg,
    absoluteGaloisGroupEquivFixingSubgroup_apply, RingEquiv.symm_apply_apply]

section MapOfAlgebra

variable [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

variable {K L} in
/-- **Mathlib's map and the fixing-subgroup model differ by an inner automorphism**: for a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, there is `c` in
the subgroup of `G_K` fixing `σ(L)` such that, read on separable closures,
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is the conjugate by `c` of the image of `g` under
`absoluteGaloisGroupEquivFixingSubgroup K L σ`, for every `g ∈ G_L`. Mathlib's map is conjugation
by the isomorphism `algebraicClosureAlgEquiv K L`, whose inverse extends `σ`, so this is
`exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`. -/
theorem exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj
    (hσ : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (σ x) =
      algebraMap L (AlgebraicClosure L) x) :
    ∃ c ∈ σ.fieldRange.fixingSubgroup, ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.mapOfAlgebra K L g) =
        c * absoluteGaloisGroupEquivFixingSubgroup K L σ (absoluteGaloisGroupRestrictEquiv L g) *
          c⁻¹ := by
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  let E := algebraicClosureAlgEquiv K L
  -- `E⁻¹` extends `σ`, and conjugation by it is Mathlib's map; `E⁻¹` is read as a ring
  -- isomorphism through `AlgEquiv.toRingEquiv`, which does not change it as a function.
  obtain ⟨γ, hγ, hconj⟩ :=
    exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj K L σ
      E.symm.toRingEquiv fun x ↦
        (congrArg E.symm (hσ x)).symm.trans (algebraicClosureAlgEquiv_symm_algebraMap K L _)
  refine ⟨γ⁻¹, inv_mem hγ, fun g ↦ ?_⟩
  rw [hconj g (Field.absoluteGaloisGroup.mapOfAlgebra K L g) fun y ↦
    (absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm K L g y).symm]
  group

end MapOfAlgebra

/-! ### The induced map of absolute Galois groups -/

/-- **The inverse identification `Kˢ ≃ₐ[K] Lˢ`**: the inverse of
`separableClosureRingEquiv K L σ`, which is `K`-linear. Along it, the map `G_L → G_K` of
`absoluteGaloisGroupMap` realizes `G_L` as the subgroup of `G_K` fixing `σ(L)`
(`absoluteGaloisGroupMap_separableClosureAlgEquiv`). -/
def separableClosureAlgEquiv : SeparableClosure K ≃ₐ[K] SeparableClosure L :=
  AlgEquiv.ofCommutes (e := (separableClosureRingEquiv K L σ).symm)
    (separableClosureRingEquiv_symm_algebraMap_base K L σ)

/-- `separableClosureAlgEquiv K L σ` is the inverse of `separableClosureRingEquiv K L σ`. -/
@[simp]
theorem separableClosureAlgEquiv_apply (y : SeparableClosure K) :
    separableClosureAlgEquiv K L σ y = (separableClosureRingEquiv K L σ).symm y :=
  (rfl)

/-- **Along `separableClosureAlgEquiv K L σ`, the map `G_L → G_K` is the identification of `G_L`
with the subgroup fixing `σ(L)`**, followed by the inclusion of that subgroup. -/
theorem absoluteGaloisGroupMap_separableClosureAlgEquiv :
    absoluteGaloisGroupMap
        (separableClosureAlgEquiv K L σ : SeparableClosure K →ₐ[K] SeparableClosure L) =
      (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom :=
  ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_eq_iff _).2 fun y ↦ by simp

variable {K L} in
/-- **The image of `G_L` in `G_K` is the fixing subgroup of `L`**: if the embedding `σ : L → Kˢ`
corresponds to the inclusion `L ⊆ Lˢ` under `τ : Kˢ → Lˢ`, then the image of the map `G_L → G_K`
along `τ` is the subgroup fixing `σ(L)`. -/
theorem _root_.AlgHom.range_absoluteGaloisGroupMap_eq_fixingSubgroup
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {σ : L →ₐ[K] SeparableClosure K}
    (hσ : ∀ x, τ (σ x) = algebraMap L _ x) :
    (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range =
      σ.fieldRange.fixingSubgroup := by
  have : Algebra.IsSeparable K L := .of_algHom K _ σ
  have : Algebra.IsSeparable K (SeparableClosure L) := .trans K L _
  let e := (AlgEquiv.ofBijective τ τ.bijective_of_isSepClosed_of_isSeparable).symm
  have he (x) : e (τ x) = x := e.apply_symm_apply x
  obtain rfl : (e : SeparableClosure L →ₐ[K] SeparableClosure K).comp
      (IsScalarTower.toAlgHom K L _) = σ :=
    AlgHom.ext fun x ↦ (congrArg e (hσ x)).symm.trans (he _)
  refine le_antisymm ?_ fun h hh ↦ ⟨(e.restrictScalarsAutCongr L).symm ⟨h, hh⟩, ?_⟩
  · rintro _ ⟨g, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    exact τ.injective <| (absoluteGaloisGroupMap_commutes τ g _).trans <|
      (congrArg g (hσ x)).trans <| (g.commutes x).trans (hσ x).symm
  · exact (absoluteGaloisGroupMap_eq_iff τ).2 fun x ↦
      (e.restrictScalarsAutCongr_symm_apply_apply L _ _).trans (congrArg (τ <| h ·) (he x))

variable {K}

variable {L} in
/-- **Open subgroups containing the image of an absolute Galois group.** Let `L/K` be an extension
and `V` an open subgroup of `G_K` that contains the image of `G_L` along `τ : Kˢ → Lˢ`. Then `V`
contains the image of `G_E`, along a suitable embedding `Kˢ → Eˢ`, for some finite separable
subextension `E` of `L/K`. -/
theorem _root_.AlgHom.exists_range_absoluteGaloisGroupMap_le_of_isOpen
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) {V : Subgroup (AbsoluteGaloisGroup K)}
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) (hτ : ∀ g, absoluteGaloisGroupMap τ g ∈ V) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      ∃ τ' : SeparableClosure K →ₐ[K] SeparableClosure E, ∀ g, absoluteGaloisGroupMap τ' g ∈ V := by
  -- `V` is the subgroup fixing a finite extension `M` of `K` in `Kˢ`
  let M : IntermediateField K (SeparableClosure K) := fixedField V
  have hM : M.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩
  have : FiniteDimensional K M := (InfiniteGalois.isOpen_iff_finite M).1 (by rw [hM]; exact hV)
  -- `τ` carries `M` into `L`
  let ι : L →ₐ[K] SeparableClosure L := IsScalarTower.toAlgHom K L _
  have hι (y : M) : τ.comp M.val y ∈ ι.range := by
    obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (τ y)).2 fun g ↦ by
      rw [← absoluteGaloisGroupMap_commutes τ g]
      exact congrArg τ ((mem_fixedField_iff V _).1 y.property _ (hτ g))
    exact ⟨z, hz⟩
  let j : M →ₐ[K] L := ((AlgEquiv.ofInjectiveField ι).symm : ι.range →ₐ[K] L).comp
    ((τ.comp M.val).codRestrict ι.range hι)
  let e : M ≃ₐ[K] j.fieldRange := AlgEquiv.ofInjectiveField j
  obtain ⟨σ, hσ⟩ := (algHomFieldRangeEquiv M).symm e.symm
  refine ⟨j.fieldRange, e.toLinearEquiv.finiteDimensional, .of_algHom K _ σ,
    separableClosureAlgEquiv K _ σ, fun g ↦ ?_⟩
  have hle : σ.fieldRange.fixingSubgroup ≤ V := (hσ ▸ hM).le
  rw [absoluteGaloisGroupMap_separableClosureAlgEquiv]
  exact hle (absoluteGaloisGroupEquivFixingSubgroup K _ σ g).property

/-- The absolute Galois group of a separable intermediate field `M` of `AlgebraicClosure K`
is topologically isomorphic to `M.fixingSubgroup` in `Field.absoluteGaloisGroup K`.
The isomorphism uses `TauCeti.absoluteGaloisGroupEquivFixingSubgroup` for the inclusion of `M`
in `SeparableClosure K`. -/
def _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M] :
    Field.absoluteGaloisGroup M ≃ₜ* ↥M.fixingSubgroup :=
  let hM := le_separableClosure K (AlgebraicClosure K) M
  ((absoluteGaloisGroupRestrictEquiv M).trans
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM))).trans
      (M.fixingSubgroupSeparableClosureRestrictEquiv hM).symm

/-- On `SeparableClosure K`, the fixing-subgroup comparison acts by conjugating the
restriction of the automorphism to `SeparableClosure M`. -/
@[simp]
theorem _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup_apply
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M]
    (g : Field.absoluteGaloisGroup M) (y : SeparableClosure K) :
    (M.absoluteGaloisGroupEquivFixingSubgroup g : Gal(AlgebraicClosure K/K)) y =
      ↑(separableClosureRingEquiv K M (inclusion (le_separableClosure K (AlgebraicClosure K) M))
        (absoluteGaloisGroupRestrictEquiv M g
          ((separableClosureRingEquiv K M
            (inclusion (le_separableClosure K (AlgebraicClosure K) M))).symm y))) := by
  let hM := le_separableClosure K (AlgebraicClosure K) M
  let a : ↥(restrict hM).fixingSubgroup :=
    TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM)
      (absoluteGaloisGroupRestrictEquiv M g)
  have h : M.absoluteGaloisGroupEquivFixingSubgroup g =
      (M.fixingSubgroupSeparableClosureRestrictEquiv hM).symm a := rfl
  rw [h, M.fixingSubgroupSeparableClosureRestrictEquiv_symm_apply_coe hM a,
    separableClosureRestrictEquiv_symm_apply_coe]
  exact congrArg Subtype.val
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply K M (inclusion hM) _ y)

/-- After restriction to `SeparableClosure M`, the inverse fixing-subgroup comparison acts
by conjugating the restriction of the given automorphism of `AlgebraicClosure K`. -/
@[simp]
theorem _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup_symm_apply
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M]
    (g : ↥M.fixingSubgroup) (x : SeparableClosure M) :
    absoluteGaloisGroupRestrictEquiv M (M.absoluteGaloisGroupEquivFixingSubgroup.symm g) x =
      (separableClosureRingEquiv K M
        (inclusion (le_separableClosure K (AlgebraicClosure K) M))).symm
        (separableClosureRestrictEquiv K (AlgebraicClosure K) g
          (separableClosureRingEquiv K M (inclusion (le_separableClosure K (AlgebraicClosure K) M))
            x)) := by
  let hM := le_separableClosure K (AlgebraicClosure K) M
  let a : ↥(inclusion hM).fieldRange.fixingSubgroup :=
    M.fixingSubgroupSeparableClosureRestrictEquiv hM g
  have ha : (a : AbsoluteGaloisGroup K) = separableClosureRestrictEquiv K (AlgebraicClosure K) g :=
    M.fixingSubgroupSeparableClosureRestrictEquiv_apply_coe hM g
  have h : M.absoluteGaloisGroupEquivFixingSubgroup.symm g =
      (absoluteGaloisGroupRestrictEquiv M).symm
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM)).symm a) := rfl
  rw [h, ContinuousMulEquiv.apply_symm_apply,
    TauCeti.absoluteGaloisGroupEquivFixingSubgroup_symm_apply, ha]

/-! ### Intermediate fields of the separable closure -/

section IntermediateField

variable (F : IntermediateField K (SeparableClosure K))

/-- The `F`-algebra structure of `Fˢ` for an intermediate field `F` of `Kˢ / K`. This shortcut
is the instance found by the default search, which first explores the algebra structures that
`F` inherits from `Kˢ` and its algebraic closure and runs out of its time budget before reaching
it. -/
instance _root_.IntermediateField.instAlgebraSeparableClosure :
    Algebra F (SeparableClosure F) :=
  IntermediateField.algebra' _

/-- **The separable closure of an intermediate field `F` of `Kˢ / K` is `Kˢ`**, as an
`F`-algebra isomorphism `Fˢ ≃ₐ[F] Kˢ`: the identification `TauCeti.separableClosureRingEquiv`
along the inclusion of `F`, which is `F`-linear for the `F`-algebra structure of `Kˢ` as an
intermediate field. -/
def _root_.IntermediateField.separableClosureAlgEquiv :
    SeparableClosure F ≃ₐ[F] SeparableClosure K :=
  AlgEquiv.ofCommutes (e := separableClosureRingEquiv K F F.val)
    (separableClosureRingEquiv_algebraMap K F F.val)

/-- `IntermediateField.separableClosureAlgEquiv F` is `TauCeti.separableClosureRingEquiv` along
the inclusion of `F`. -/
@[simp]
theorem _root_.IntermediateField.separableClosureAlgEquiv_apply (x : SeparableClosure F) :
    F.separableClosureAlgEquiv x = separableClosureRingEquiv K F F.val x :=
  (rfl)

/-- The inverse of `IntermediateField.separableClosureAlgEquiv F` is the inverse of
`TauCeti.separableClosureRingEquiv` along the inclusion of `F`. -/
@[simp]
theorem _root_.IntermediateField.separableClosureAlgEquiv_symm_apply (y : SeparableClosure K) :
    F.separableClosureAlgEquiv.symm y = (separableClosureRingEquiv K F F.val).symm y :=
  (rfl)

/-- **The fixing subgroup of an intermediate field `F` of `Kˢ / K` is the absolute Galois group of
`F`**, as topological groups: `TauCeti.absoluteGaloisGroupEquivFixingSubgroup` along the inclusion
of `F`, whose image `F.val.fieldRange` is `F`, inverted. It conjugates by
`IntermediateField.separableClosureAlgEquiv F`. -/
def _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup :
    F.fixingSubgroup ≃ₜ* AbsoluteGaloisGroup F :=
  let e := absoluteGaloisGroupEquivFixingSubgroup K F F.val
  have h : F.val.fieldRange.fixingSubgroup = F.fixingSubgroup := by rw [fieldRange_val]
  { toMulEquiv := (e.toMulEquiv.trans (MulEquiv.subgroupCongr h)).symm
    continuous_toFun := e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
    continuous_invFun := e.continuous.subtypeVal.subtype_mk _ }

/-- `IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup F` conjugates by the identification
`IntermediateField.separableClosureAlgEquiv F` of separable closures. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_apply
    (h : F.fixingSubgroup) (x : SeparableClosure F) :
    F.fixingSubgroupEquivAbsoluteGaloisGroup h x =
      F.separableClosureAlgEquiv.symm
        ((h : AbsoluteGaloisGroup K) (F.separableClosureAlgEquiv x)) :=
  absoluteGaloisGroupEquivFixingSubgroup_symm_apply K F F.val ⟨h.val, by simp⟩ x

/-- The inverse of `IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup F` conjugates back by
the identification `IntermediateField.separableClosureAlgEquiv F` of separable closures. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_symm_apply
    (g : AbsoluteGaloisGroup F) (y : SeparableClosure K) :
    (F.fixingSubgroupEquivAbsoluteGaloisGroup.symm g : AbsoluteGaloisGroup K) y =
      F.separableClosureAlgEquiv (g (F.separableClosureAlgEquiv.symm y)) :=
  absoluteGaloisGroupEquivFixingSubgroup_apply K F F.val g y

end IntermediateField

end TauCeti
