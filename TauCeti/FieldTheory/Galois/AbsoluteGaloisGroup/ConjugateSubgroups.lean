/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.Normal.Embeddings
import Mathlib.GroupTheory.IndexNormal

/-!
# Fixing subgroups of conjugate embeddings

Two embeddings of a finite separable extension into a separable closure differ by an
automorphism of that closure. Their images are therefore conjugate intermediate fields, and
the Galois correspondence carries them to conjugate open subgroups of the absolute Galois
group. This is the subgroup comparison used when transporting restriction, corestriction,
and the Evens norm between different choices of embedding.

The automorphism carrying one embedding to the other comes from the transitive action on
embeddings in `TauCeti.FieldTheory.Normal.Embeddings`. Conjugacy of the fixing subgroups
follows from the corresponding stabilizer conjugacy theorem. The finer statement
`TauCeti.exists_galoisSubgroupEquiv_eq_conj` says that the two identifications of the absolute
Galois group of `L` with these subgroups differ by conjugation by a single element of `G_K`;
`TauCeti.exists_galoisSubgroupComparison_eq_conj` is the same fact read on the comparison
`TauCeti.galoisSubgroupComparison` of the two subgroups through `G_L`, and
`TauCeti.exists_absoluteGaloisGroupExtend_eq_conj_absoluteGaloisGroupExtend` the same fact for the
embeddings `TauCeti.absoluteGaloisGroupExtend` of `G_L` into `G_K`.

The same holds for any other way of realizing `G_L` inside `G_K`: if a ring isomorphism
`e : AlgebraicClosure L ≃+* AlgebraicClosure K` of algebraic closures extends the embedding `σ`,
then conjugation by `e` agrees with `TauCeti.absoluteGaloisGroupEquivFixingSubgroup K L σ` up to
conjugation by a single element of `G_K` fixing `σ(L)`, for any `L/K`
(`TauCeti.exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`, in
`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension`), and so, for `L/K` finite, with
`TauCeti.absoluteGaloisGroupExtend K L σ` up to conjugation by an element of its image
(`TauCeti.exists_absoluteGaloisGroupExtend_eq_conj`). The isomorphism `e` restricts to the
separable closures because separability over `L` and over `K` agree, `L/K` being separable.

The main instance is Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra K L`, which is conjugation
by the inverse of `TauCeti.algebraicClosureAlgEquiv K L`. For `L/K` finite and `σ` compatible with
the embedding `Kᵃˡᵍ → Lᵃˡᵍ`, it is `absoluteGaloisGroupExtend K L σ` conjugated by an element of
its image
(`TauCeti.exists_mem_range_absoluteGaloisGroupExtend_absoluteGaloisGroup_mapOfAlgebra_eq_conj`).
So the two maps send every normal subgroup of `G_L` to the same subgroup of `G_K`
(`TauCeti.map_absoluteGaloisGroup_mapOfAlgebra_eq_map_absoluteGaloisGroupExtend`), and statements
about normal subgroups of `G_L`, such as its ramification subgroups, can be read in `G_K` through
either map.
-/

public section

namespace TauCeti

universe u v

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]

/-- The open subgroups of `G_K` fixing two embedded copies of a finite extension `L/K`
are conjugate. The conjugating automorphism extends the natural `K`-algebra isomorphism
between the two copies of `L`. -/
theorem galoisSubgroup_conj [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) :
    ∃ g : AbsoluteGaloisGroup K,
      (galoisSubgroup K L τ).toSubgroup =
        (galoisSubgroup K L σ).toSubgroup.map (MulAut.conj g).toMonoidHom := by
  simpa only [galoisSubgroup_toSubgroup] using
    AlgHom.fixingSubgroup_fieldRange_conj σ τ

/-- **The identifications of `G_L` with the subgroups cut out by two embeddings differ by an
inner automorphism of `G_K`**: for `K`-embeddings `σ τ : L →ₐ[K] Kˢ` there is `γ : G_K` with
`galoisSubgroupEquiv K L τ x = γ * galoisSubgroupEquiv K L σ x * γ⁻¹` for every `x : G_L`. The
element `γ` is the automorphism of `Kˢ` carrying the identification of separable closures attached
to `σ` to the one attached to `τ`. -/
theorem exists_galoisSubgroupEquiv_eq_conj [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) :
    ∃ γ : AbsoluteGaloisGroup K, ∀ x : AbsoluteGaloisGroup L,
      (galoisSubgroupEquiv K L τ x : AbsoluteGaloisGroup K) =
        γ * galoisSubgroupEquiv K L σ x * γ⁻¹ := by
  let eσ := separableClosureRingEquiv K L σ
  let eτ := separableClosureRingEquiv K L τ
  -- `γ = eτ ∘ eσ⁻¹` fixes `K`, so it is an element of `G_K`.
  let γ : AbsoluteGaloisGroup K := AlgEquiv.ofCommutes (e := eσ.symm.trans eτ) fun c => by
    rw [RingEquiv.trans_apply, eσ.symm_apply_eq.2 (separableClosureRingEquiv_algebraMap_base
      K L σ c).symm, separableClosureRingEquiv_algebraMap_base]
  have hγ (w : SeparableClosure L) : γ (eσ w) = eτ w := by simp [γ]
  have hγ' (w : SeparableClosure L) : γ⁻¹ (eτ w) = eσ w := by
    rw [← hγ, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  refine ⟨γ, fun x => AlgEquiv.ext fun y => ?_⟩
  obtain ⟨w, rfl⟩ := eτ.surjective y
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγ',
    galoisSubgroupEquiv_apply_separableClosureRingEquiv,
    galoisSubgroupEquiv_apply_separableClosureRingEquiv, hγ]

/-- **The embeddings of `G_L` into `G_K` along two embeddings of `L` differ by an inner
automorphism of `G_K`**: for `K`-embeddings `σ τ : L →ₐ[K] Kˢ` there is `γ : G_K` with
`absoluteGaloisGroupExtend K L τ x = γ * absoluteGaloisGroupExtend K L σ x * γ⁻¹` for every
`x : G_L`. This is `exists_galoisSubgroupEquiv_eq_conj` read in `Field.absoluteGaloisGroup K`. -/
theorem exists_absoluteGaloisGroupExtend_eq_conj_absoluteGaloisGroupExtend [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) :
    ∃ γ : Field.absoluteGaloisGroup K, ∀ x : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupExtend K L τ x = γ * absoluteGaloisGroupExtend K L σ x * γ⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_galoisSubgroupEquiv_eq_conj K L σ τ
  refine ⟨(absoluteGaloisGroupRestrictEquiv K).symm γ,
    fun x ↦ (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩
  rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply,
    absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
    absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend, hγ]

/-- **The comparison of the subgroups cut out by two embeddings**: for `K`-embeddings
`σ τ : L →ₐ[K] Kˢ`, the isomorphism `galoisSubgroup K L τ ≃ₜ* galoisSubgroup K L σ` through `G_L`,
the inverse of `galoisSubgroupEquiv K L τ` followed by `galoisSubgroupEquiv K L σ`. By
`exists_galoisSubgroupComparison_eq_conj` it is conjugation by an element of `G_K`. -/
noncomputable def galoisSubgroupComparison [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) :
    (galoisSubgroup K L τ).toSubgroup ≃ₜ* (galoisSubgroup K L σ).toSubgroup :=
  (galoisSubgroupEquiv K L τ).symm.trans (galoisSubgroupEquiv K L σ)

/-- `galoisSubgroupComparison K L σ τ` passes through `G_L`. -/
@[simp]
theorem galoisSubgroupComparison_apply [FiniteDimensional K L] (σ τ : L →ₐ[K] SeparableClosure K)
    (v : (galoisSubgroup K L τ).toSubgroup) :
    galoisSubgroupComparison K L σ τ v =
      galoisSubgroupEquiv K L σ ((galoisSubgroupEquiv K L τ).symm v) := by
  rw [galoisSubgroupComparison, ContinuousMulEquiv.trans_apply]

/-- **The comparison of the subgroups cut out by two embeddings is conjugation**: for `K`-embeddings
`σ τ : L →ₐ[K] Kˢ` there is `γ : G_K` such that `galoisSubgroupComparison K L σ τ`, passing from
`galoisSubgroup K L τ` to `galoisSubgroup K L σ` through `G_L`, is `v ↦ γ⁻¹ * v * γ`. -/
theorem exists_galoisSubgroupComparison_eq_conj [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) :
    ∃ γ : AbsoluteGaloisGroup K, ∀ v : (galoisSubgroup K L τ).toSubgroup,
      (galoisSubgroupComparison K L σ τ v : AbsoluteGaloisGroup K) = γ⁻¹ * v * γ := by
  obtain ⟨γ, hγ⟩ := exists_galoisSubgroupEquiv_eq_conj K L σ τ
  refine ⟨γ, fun v => ?_⟩
  have h := hγ ((galoisSubgroupEquiv K L τ).symm v)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  simp [h, mul_assoc]

/-- **`absoluteGaloisGroupExtend` is conjugation by any extension of the embedding, up to an inner
automorphism of `G_K` fixing `σ(L)`.** Let `e : AlgebraicClosure L ≃+* AlgebraicClosure K` be a
ring isomorphism of algebraic closures that extends `σ : L →ₐ[K] Kˢ`. There is `γ` in the image of
`absoluteGaloisGroupExtend K L σ` such that, whenever `τ' ∈ G_K` corresponds to `τ ∈ G_L` under `e`
(that is, `e ∘ τ = τ' ∘ e`), the image of `τ` under `absoluteGaloisGroupExtend K L σ` is
`γ * τ' * γ⁻¹`. This is `exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj`
read in `Field.absoluteGaloisGroup K`. -/
theorem exists_absoluteGaloisGroupExtend_eq_conj [FiniteDimensional K L]
    (σ : L →ₐ[K] SeparableClosure K) (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : L, e (algebraMap L (AlgebraicClosure L) x) = σ x) :
    ∃ γ ∈ (absoluteGaloisGroupExtend K L σ).range, ∀ (τ : Field.absoluteGaloisGroup L)
      (τ' : Field.absoluteGaloisGroup K), (∀ y, e (τ.toRingEquiv y) = τ'.toRingEquiv (e y)) →
        absoluteGaloisGroupExtend K L σ τ = γ * τ' * γ⁻¹ := by
  obtain ⟨γ, hγ, hconj⟩ :=
    exists_mem_fixingSubgroup_absoluteGaloisGroupEquivFixingSubgroup_eq_conj K L σ e he
  refine ⟨(absoluteGaloisGroupRestrictEquiv K).symm γ,
    (mem_range_absoluteGaloisGroupExtend_iff K L σ).2 ?_, fun τ τ' hτ ↦ ?_⟩
  · rwa [ContinuousMulEquiv.apply_symm_apply, ← OpenSubgroup.mem_toSubgroup,
      galoisSubgroup_toSubgroup]
  refine (absoluteGaloisGroupRestrictEquiv K).injective ?_
  rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply,
    absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend, ← hconj τ τ' hτ]
  -- `galoisSubgroupEquiv K L σ` is `absoluteGaloisGroupEquivFixingSubgroup K L σ` at the open
  -- subgroup.
  exact AlgEquiv.ext fun y ↦ by
    rw [galoisSubgroupEquiv_apply, absoluteGaloisGroupEquivFixingSubgroup_apply]

section MapOfAlgebra

variable {K L} [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)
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
  -- As in `exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq_conj`, `E⁻¹` extends `σ`
  -- and conjugation by it is Mathlib's map.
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
theorem map_absoluteGaloisGroup_mapOfAlgebra_eq_map_absoluteGaloisGroupExtend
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

end MapOfAlgebra

/-- **The subgroup cut out by a quadratic extension is independent of its embedding.**
For a quadratic extension `L/K`, any two embeddings of `L` into the separable closure have the
same fixing subgroup of `G_K`. -/
theorem galoisSubgroup_eq_of_finrank_eq_two [FiniteDimensional K L]
    (σ τ : L →ₐ[K] SeparableClosure K) (hL : Module.finrank K L = 2) :
    galoisSubgroup K L σ = galoisSubgroup K L τ := by
  -- The two fixing subgroups are conjugate, and an index-two subgroup is normal.
  apply OpenSubgroup.toSubgroup_injective
  obtain ⟨g, hg⟩ := galoisSubgroup_conj K L σ τ
  let _ : (galoisSubgroup K L σ).toSubgroup.Normal :=
    Subgroup.normal_of_index_eq_two ((galoisSubgroup_index K L σ).trans hL)
  rw [hg]
  simpa only [MulEquiv.toMonoidHom_eq_coe] using
    (Subgroup.Normal.map_conj_eq (H := (galoisSubgroup K L σ).toSubgroup) g).symm

end TauCeti
