/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups

/-!
# Mathlib's map of absolute Galois groups and the fixing-subgroup model

There are two ways of reading the absolute Galois group `G_L = Field.absoluteGaloisGroup L` of an
extension `L/K` inside `G_K = Field.absoluteGaloisGroup K`. Both land on the subgroup fixing the
image of `L`, and this file shows that they agree up to an inner automorphism of it.

* **Through the separable closures.** A `K`-embedding `σ : L → Kˢ` identifies `G_L` with the
  subgroup of `G_K` fixing `σ(L)` (`TauCeti.absoluteGaloisGroupEquivFixingSubgroup`, and
  `TauCeti.absoluteGaloisGroupExtend K L σ` for `L/K` finite; for an intermediate field of
  `Kᵃˡᵍ/K` the image is its fixing subgroup,
  `TauCeti.range_absoluteGaloisGroupExtend_eq_fixingSubgroup`).
* **Through the algebraic closures.** Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra K L`
  depends on an embedding `Kᵃˡᵍ → Lᵃˡᵍ`. When it is compatible with a `K`-embedding
  `j : L → Kᵃˡᵍ`, the map is injective with image the subgroup fixing `j(L)`
  (`TauCeti.range_absoluteGaloisGroup_mapOfAlgebra`).

When `j` comes from `σ : L → Kˢ`, Mathlib's map is the separable-closure model conjugated by an
element of that subgroup: it is conjugation by the isomorphism
`TauCeti.algebraicClosureAlgEquiv K L`, whose inverse extends `σ`, and
`TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj` compares any
such conjugation with the separable-closure model. Consequently, for `L/K` finite, Mathlib's map
and `absoluteGaloisGroupExtend K L σ` send every normal subgroup of `G_L` to the same subgroup of
`G_K`.

So for a finite `L/K` and `σ` compatible with the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, statements about normal
subgroups of `G_L`, such as its ramification subgroups, can be read in `G_K` through either
model.

## Main results

* `TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj`,
  `TauCeti.exists_mem_range_absoluteGaloisGroupExtend_absoluteGaloisGroup_mapOfAlgebra_eq_conj`:
  `mapOfAlgebra K L` is the separable-closure model conjugated by an element of its image.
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

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

/-- **Mathlib's map and the fixing-subgroup model differ by an inner automorphism**: for a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, there is `c` in
the subgroup of `G_K` fixing `σ(L)` such that, read on separable closures,
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is the conjugate by `c` of the image of `g` under
`absoluteGaloisGroupEquivFixingSubgroup K L σ`, for every `g ∈ G_L`. Mathlib's map is conjugation
by the isomorphism `algebraicClosureAlgEquiv K L`, whose inverse extends `σ`, so this is
`exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`. -/
theorem exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj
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
        (congrArg E.symm (hσ x)).symm.trans (algebraicClosureAlgEquiv_symm_algebraMap K L _)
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
theorem exists_mem_range_absoluteGaloisGroupExtend_absoluteGaloisGroup_mapOfAlgebra_eq_conj :
    ∃ c ∈ (absoluteGaloisGroupExtend K L σ).range, ∀ g : Field.absoluteGaloisGroup L,
      Field.absoluteGaloisGroup.mapOfAlgebra K L g =
        c * absoluteGaloisGroupExtend K L σ g * c⁻¹ := by
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K (SeparableClosure K) σ
  let E := algebraicClosureAlgEquiv K L
  -- As in `exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj`, `E⁻¹` extends `σ`.
  obtain ⟨γ, hγ, hconj⟩ := exists_absoluteGaloisGroupExtend_eq_conj K L σ E.symm.toRingEquiv
    fun x ↦ (congrArg E.symm (hσ x)).symm.trans (algebraicClosureAlgEquiv_symm_algebraMap K L _)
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
  obtain ⟨_, ⟨m, rfl⟩, hconj⟩ :=
    exists_mem_range_absoluteGaloisGroupExtend_absoluteGaloisGroup_mapOfAlgebra_eq_conj σ hσ
  -- Mathlib's map is `absoluteGaloisGroupExtend` after conjugating by `m` in `G_L`, which
  -- preserves `N`.
  have hm : (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K) =
      (absoluteGaloisGroupExtend K L σ).comp (MulAut.conj m : _ →* _) :=
    MonoidHom.ext fun g ↦ (hconj g).trans <| by
      rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_mul, map_inv]
  rw [hm, ← Subgroup.map_map, Subgroup.Normal.map_conj_eq]

end Finite

end TauCeti
