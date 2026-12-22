/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups

/-!
# The absolute Galois group of a subextension of `Kᵃˡᵍ` as its fixing subgroup

There are two ways of reading the absolute Galois group `G_L = Field.absoluteGaloisGroup L` of an
extension `L/K` inside `G_K = Field.absoluteGaloisGroup K`. This file shows that both land on the
subgroup fixing the image of `L`, and that they agree up to an inner automorphism of it.

* **Through the separable closures.** A `K`-embedding `σ : L → Kˢ` identifies `G_L` with the
  subgroup of `G_K` fixing `σ(L)` (`TauCeti.absoluteGaloisGroupEquivFixingSubgroup`, and
  `TauCeti.absoluteGaloisGroupExtend K L σ` for `L/K` finite). For an intermediate field `M` of
  `Kᵃˡᵍ/K` and the embedding induced by the inclusion, the image is `M.fixingSubgroup`, and for
  `M/K` finite separable the isomorphism `IntermediateField.absoluteGaloisGroupEquivFixingSubgroup`
  followed by the inclusion is `absoluteGaloisGroupExtend`.
* **Through the algebraic closures.** Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra K L`
  depends on an embedding `Kᵃˡᵍ → Lᵃˡᵍ`. When it is compatible with a `K`-embedding
  `j : L → Kᵃˡᵍ`, the map is injective with image the subgroup fixing `j(L)`; this needs no
  separability. When `j` comes from `σ : L → Kˢ`, the map is the separable-closure model
  conjugated by an element of that subgroup: Mathlib's map is conjugation by the isomorphism
  `TauCeti.algebraicClosureAlgEquiv K L`, whose inverse extends `σ`, and
  `TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj` compares any
  such conjugation with the separable-closure model. Consequently, for `L/K` finite, Mathlib's map
  and `absoluteGaloisGroupExtend K L σ` send every normal subgroup of `G_L` to the same subgroup of
  `G_K`.

So for a finite `L/K` and `σ` compatible with the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, statements about normal
subgroups of `G_L`, such as its ramification subgroups, can be read in `G_K` through either
model.

## Main results

* `TauCeti.range_absoluteGaloisGroupExtend_eq_fixingSubgroup`: for a finite intermediate field `M`
  of `Kᵃˡᵍ/K` embedded into `Kˢ` by the inclusion, the image of `G_M` in `G_K` is
  `M.fixingSubgroup`.
* `IntermediateField.coe_absoluteGaloisGroupEquivFixingSubgroup_apply`: for such `M` separable,
  the isomorphism `G_M ≃ₜ* M.fixingSubgroup` followed by the inclusion is
  `absoluteGaloisGroupExtend`.
* `TauCeti.range_absoluteGaloisGroup_mapOfAlgebra`: the image of `mapOfAlgebra K L` is the
  subgroup fixing `j(L)`.
* `TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq`,
  `TauCeti.exists_mem_range_absoluteGaloisGroup_mapOfAlgebra_eq`: `mapOfAlgebra K L` is the
  separable-closure model conjugated by an element of its image.
* `TauCeti.map_absoluteGaloisGroup_mapOfAlgebra_eq_of_normal`: for finite `L/K` and `σ`
  compatible with the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, both models send a normal subgroup of `G_L` to the
  same subgroup of `G_K`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VI §1, for the
  absolute Galois group of an extension as a subgroup of `G_K`.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable {K : Type*} [Field K] (M : IntermediateField K (AlgebraicClosure K))

/-! ### The model through the separable closure -/

section Extend

variable [FiniteDimensional K M]

/-- **The image of `G_M` in `G_K` is the fixing subgroup of `M`**, for a finite subextension `M`
of `Kᵃˡᵍ/K` embedded into `SeparableClosure K` by a map `σ` that is the inclusion on elements. -/
theorem range_absoluteGaloisGroupExtend_eq_fixingSubgroup (σ : M →ₐ[K] SeparableClosure K)
    (hσ : ∀ x : M, (σ x : AlgebraicClosure K) = x) :
    (absoluteGaloisGroupExtend K M σ).range = M.fixingSubgroup := by
  ext g
  refine (mem_range_absoluteGaloisGroupExtend_iff K M σ).trans <|
    (mem_galoisSubgroup_iff K M σ).trans <| Iff.trans ?_ (mem_fixingSubgroup_iff M g).symm
  rw [Subtype.forall]
  refine forall₂_congr fun x hx ↦ Subtype.ext_iff.trans (Eq.congr ?_ (hσ ⟨x, hx⟩))
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply K g _).trans
    (congrArg (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) g) (hσ ⟨x, hx⟩))

variable [Algebra.IsSeparable K M]

/-- **The isomorphism `G_M ≃ₜ* M.fixingSubgroup` followed by the inclusion is
`absoluteGaloisGroupExtend`** along the inclusion of the finite separable `M` into
`SeparableClosure K`. -/
theorem _root_.IntermediateField.coe_absoluteGaloisGroupEquivFixingSubgroup_apply
    (g : Field.absoluteGaloisGroup M) :
    (M.absoluteGaloisGroupEquivFixingSubgroup g : Gal(AlgebraicClosure K/K)) =
      absoluteGaloisGroupExtend K M
        (inclusion (le_separableClosure K (AlgebraicClosure K) M)) g := by
  refine (absoluteGaloisGroupRestrictEquiv K).injective (AlgEquiv.ext fun y ↦ Subtype.ext ?_)
  rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend, galoisSubgroupEquiv_apply,
    coe_absoluteGaloisGroupRestrictEquiv_apply]
  exact M.absoluteGaloisGroupEquivFixingSubgroup_apply g y

end Extend

/-! ### Mathlib's model through the algebraic closures -/

section MapOfAlgebra

variable {L : Type*} [Field L] [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- **The image of `G_L` under Mathlib's map is the fixing subgroup of `L`**: for a `K`-embedding
`j : L → Kᵃˡᵍ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, the image of
`Field.absoluteGaloisGroup.mapOfAlgebra K L` is the subgroup of `G_K` fixing `j(L)`. The embedding
`Kᵃˡᵍ → Lᵃˡᵍ` is onto, and conjugation by it identifies the automorphisms of `Lᵃˡᵍ` over `L` with
those of `Kᵃˡᵍ` fixing `j(L)`. No separability of `L/K` is needed. -/
theorem range_absoluteGaloisGroup_mapOfAlgebra (j : L →ₐ[K] AlgebraicClosure K)
    (hj : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (j x) =
      algebraMap L (AlgebraicClosure L) x) :
    (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K).range = j.fieldRange.fixingSubgroup := by
  have := Algebra.IsAlgebraic.of_injective j j.injective
  have hφ := (algebraMap_algebraicClosure_bijective K L).1
  ext h
  refine (mem_range_absoluteGaloisGroup_mapOfAlgebra_iff K L).trans
    ⟨fun hh ↦ (mem_fixingSubgroup_iff _ h).2 fun _ ⟨x, hx⟩ ↦ ?_, fun hh x y hy ↦ ?_⟩
  · subst hx
    exact hφ ((hh x (j x) (hj x)).trans (hj x).symm)
  · -- The preimage `y` of `x` is `j x`, which `h` fixes.
    obtain rfl : y = j x := hφ (hy.trans (hj x).symm)
    exact (congrArg _ ((mem_fixingSubgroup_iff _ h).1 hh _ ⟨x, rfl⟩)).trans hy

/-- **Mathlib's map and the fixing-subgroup model differ by an inner automorphism**: for a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, there is `c` in
the subgroup of `G_K` fixing `σ(L)` such that, read on separable closures,
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is the conjugate by `c` of the image of `g` under
`absoluteGaloisGroupEquivFixingSubgroup K L σ`, for every `g ∈ G_L`. Mathlib's map is conjugation
by the isomorphism `algebraicClosureAlgEquiv K L`, whose inverse extends `σ`, so this is
`exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`. -/
theorem exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq
    (σ : L →ₐ[K] SeparableClosure K)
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
        E.symm_apply_eq.2 ((algebraicClosureAlgEquiv_apply K L _).trans (hσ x)).symm
  refine ⟨γ⁻¹, inv_mem hγ, fun g ↦ ?_⟩
  rw [hconj g (Field.absoluteGaloisGroup.mapOfAlgebra K L g) fun y ↦
    (absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm K L g y).symm]
  group

section Finite

variable [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
  (hσ : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (σ x) =
    algebraMap L (AlgebraicClosure L) x)
include hσ

/-- **Mathlib's map is `absoluteGaloisGroupExtend` up to an inner automorphism of its image**: for
a finite `L/K` and a `K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is
compatible, there is `c` in the image of `absoluteGaloisGroupExtend K L σ` with
`Field.absoluteGaloisGroup.mapOfAlgebra K L g = c * absoluteGaloisGroupExtend K L σ g * c⁻¹` for
every `g ∈ G_L`. Mathlib's map is conjugation by the isomorphism `algebraicClosureAlgEquiv K L`,
whose inverse extends `σ`, so this is `exists_absoluteGaloisGroupExtend_eq_conj`. -/
theorem exists_mem_range_absoluteGaloisGroup_mapOfAlgebra_eq :
    ∃ c ∈ (absoluteGaloisGroupExtend K L σ).range, ∀ g : Field.absoluteGaloisGroup L,
      Field.absoluteGaloisGroup.mapOfAlgebra K L g =
        c * absoluteGaloisGroupExtend K L σ g * c⁻¹ := by
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  let E := algebraicClosureAlgEquiv K L
  -- As in `exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq`, `E⁻¹` extends `σ`.
  obtain ⟨γ, hγ, hconj⟩ := exists_absoluteGaloisGroupExtend_eq_conj K L σ E.symm.toRingEquiv
    fun x ↦ E.symm_apply_eq.2 ((algebraicClosureAlgEquiv_apply K L _).trans (hσ x)).symm
  refine ⟨γ⁻¹, inv_mem hγ, fun g ↦ ?_⟩
  rw [hconj g (Field.absoluteGaloisGroup.mapOfAlgebra K L g) fun y ↦
    (absoluteGaloisGroup_mapOfAlgebra_apply_algebraicClosureAlgEquiv_symm K L g y).symm]
  group

/-- **Normal subgroups of `G_L` have the same image in both models**: for a finite `L/K` and a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, Mathlib's
`Field.absoluteGaloisGroup.mapOfAlgebra K L` and `absoluteGaloisGroupExtend K L σ` send every
normal subgroup of `G_L` to the same subgroup of `G_K`. -/
theorem map_absoluteGaloisGroup_mapOfAlgebra_eq_of_normal
    (N : Subgroup (Field.absoluteGaloisGroup L)) [N.Normal] :
    N.map (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K) = N.map (absoluteGaloisGroupExtend K L σ) := by
  obtain ⟨_, ⟨m, rfl⟩, hconj⟩ := exists_mem_range_absoluteGaloisGroup_mapOfAlgebra_eq σ hσ
  -- Mathlib's map is `absoluteGaloisGroupExtend` after conjugating by `m` in `G_L`, which
  -- preserves `N`.
  have hm : (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K) =
      (absoluteGaloisGroupExtend K L σ).comp (MulAut.conj m : _ →* _) :=
    MonoidHom.ext fun g ↦ (hconj g).trans <| by
      rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_mul, map_inv]
  rw [hm, ← Subgroup.map_map, Subgroup.Normal.map_conj_eq]

end Finite

end MapOfAlgebra

end TauCeti
