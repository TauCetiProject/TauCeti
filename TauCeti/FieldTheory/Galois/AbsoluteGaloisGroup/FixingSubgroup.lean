/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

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
  conjugated by an element of that subgroup, because the two models identify the separable
  closures of `K` and `L` through `L`-linear isomorphisms, which differ by an automorphism of `Kˢ`
  fixing `σ(L)`. Consequently the two models send every normal subgroup of `G_L` to the same
  subgroup of `G_K`.

So statements about normal subgroups of `G_L`, such as its ramification subgroups, can be read in
`G_K` through either model.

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
* `TauCeti.map_absoluteGaloisGroup_mapOfAlgebra_eq_of_normal`: both models send a normal subgroup
  of `G_L` to the same subgroup of `G_K`.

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
theorem range_absoluteGaloisGroupExtend_eq_fixingSubgroup {σ : M →ₐ[K] SeparableClosure K}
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
  have hφ := algebraMap_algebraicClosure_bijective K L
  refine le_antisymm ?_ fun h hh ↦ ?_
  · rintro _ ⟨g, rfl⟩
    refine (mem_fixingSubgroup_iff _ _).2 fun _ ⟨x, hx⟩ ↦ hφ.1 ?_
    subst hx
    -- `Field.absoluteGaloisGroup L` is a plain definition, so `g` is read as an automorphism of
    -- `Lᵃˡᵍ` over `L` by hand to apply `AlgEquiv.commutes`.
    let g' : Gal(AlgebraicClosure L/L) := g
    exact (absoluteGaloisGroup_mapOfAlgebra_commutes K L g (j x)).trans <|
      (congrArg _ (hj x)).trans ((g'.commutes x).trans (hj x).symm)
  · -- Conjugate `h` by the `K`-isomorphism `E : Kᵃˡᵍ ≃ Lᵃˡᵍ`; the conjugate is `L`-linear
    -- because `h` fixes `j(L)` and `E` carries `j x` to `x`. As for `g` above, `h` is read as an
    -- automorphism of `Kᵃˡᵍ` by hand.
    let h' : Gal(AlgebraicClosure K/K) := h
    let E : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom K _ _) hφ
    have hE (x : L) : E.symm (algebraMap L (AlgebraicClosure L) x) = j x :=
      E.symm_apply_eq.2 (hj x).symm
    have hfix (x : L) : h' (j x) = j x := (mem_fixingSubgroup_iff _ h).1 hh _ ⟨x, rfl⟩
    let g : Field.absoluteGaloisGroup L :=
      AlgEquiv.ofCommutes (e := (E.symm.trans (h'.trans E)).toRingEquiv) fun x ↦
        (congrArg E ((congrArg h' (hE x)).trans (hfix x))).trans (hj x)
    refine ⟨g, AlgEquiv.ext fun x ↦ hφ.1 ?_⟩
    exact (absoluteGaloisGroup_mapOfAlgebra_commutes K L g x).trans <|
      congrArg E (h'.congr_arg (E.symm_apply_apply x))

/-- **Mathlib's map and the fixing-subgroup model differ by an inner automorphism**: for a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, there is `c` in
the subgroup of `G_K` fixing `σ(L)` such that, read on separable closures,
`Field.absoluteGaloisGroup.mapOfAlgebra K L g` is the conjugate by `c` of the image of `g` under
`absoluteGaloisGroupEquivFixingSubgroup K L σ`, for every `g ∈ G_L`. The two models identify the
separable closures of `K` and `L` through two `L`-linear isomorphisms, which differ by an
automorphism of `Kˢ` fixing `σ(L)`. -/
theorem exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq
    (σ : L →ₐ[K] SeparableClosure K)
    (hσ : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (σ x) =
      algebraMap L (AlgebraicClosure L) x) :
    ∃ c ∈ σ.fieldRange.fixingSubgroup, ∀ g : Field.absoluteGaloisGroup L,
      absoluteGaloisGroupRestrictEquiv K (Field.absoluteGaloisGroup.mapOfAlgebra K L g) =
        c * absoluteGaloisGroupEquivFixingSubgroup K L σ (absoluteGaloisGroupRestrictEquiv L g) *
          c⁻¹ := by
  let τ := (separableClosureAlgEquiv K L σ : SeparableClosure K →ₐ[K] SeparableClosure L)
  -- The restricted embedding of algebraic closures is `τ` up to an automorphism `h` of `Kˢ`.
  obtain ⟨h, hτh⟩ := τ.exists_comp_eq_of_normal (separableClosureMapOfAlgebra K L)
  refine ⟨h⁻¹, inv_mem ((mem_fixingSubgroup_iff _ h).2 fun y hy ↦ ?_), fun g ↦ ?_⟩
  · -- `h` fixes `σ x` because `τ (h (σ x))` and `τ (σ x)` are both the image of `x` in `Lˢ`.
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have hτ : τ (σ x) = algebraMap L (SeparableClosure L) x :=
      (separableClosureAlgEquiv_apply K L σ (σ x)).trans
        (separableClosureRingEquiv_symm_apply_eq_algebraMap K L σ x)
    have hτh' : τ (h (σ x)) = separableClosureMapOfAlgebra K L (σ x) :=
      DFunLike.congr_fun hτh (σ x)
    have hx : separableClosureMapOfAlgebra K L (σ x) = algebraMap L (SeparableClosure L) x :=
      Subtype.ext ((coe_separableClosureMapOfAlgebra_apply K L _).trans (hσ x))
    exact τ.injective (hτh'.trans (hx.trans hτ.symm))
  · rw [inv_inv, ← absoluteGaloisGroupMap_separableClosureMapOfAlgebra, ← hτh,
      absoluteGaloisGroupMap_comp]
    exact congrArg (fun k ↦ h⁻¹ * k * h)
      (DFunLike.congr_fun (absoluteGaloisGroupMap_separableClosureAlgEquiv K L σ) _)

section Finite

variable [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
  (hσ : ∀ x : L, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (σ x) =
    algebraMap L (AlgebraicClosure L) x)
include hσ

/-- **Mathlib's map is `absoluteGaloisGroupExtend` up to an inner automorphism of its image**: for
a finite `L/K` and a `K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is
compatible, there is `c` in the image of `absoluteGaloisGroupExtend K L σ` with
`Field.absoluteGaloisGroup.mapOfAlgebra K L g = c * absoluteGaloisGroupExtend K L σ g * c⁻¹` for
every `g ∈ G_L`. -/
theorem exists_mem_range_absoluteGaloisGroup_mapOfAlgebra_eq :
    ∃ c ∈ (absoluteGaloisGroupExtend K L σ).range, ∀ g : Field.absoluteGaloisGroup L,
      Field.absoluteGaloisGroup.mapOfAlgebra K L g =
        c * absoluteGaloisGroupExtend K L σ g * c⁻¹ := by
  obtain ⟨c, hc, hconj⟩ := exists_mem_fixingSubgroup_absoluteGaloisGroup_mapOfAlgebra_eq σ hσ
  refine ⟨(absoluteGaloisGroupRestrictEquiv K).symm c,
    (mem_range_absoluteGaloisGroupExtend_iff K L σ).2 ?_, fun g ↦ ?_⟩
  · rw [ContinuousMulEquiv.apply_symm_apply, ← OpenSubgroup.mem_toSubgroup,
      galoisSubgroup_toSubgroup]
    exact hc
  · refine (absoluteGaloisGroupRestrictEquiv K).injective ?_
    rw [hconj, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply,
      absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend]
    refine congrArg (fun k ↦ c * k * c⁻¹) (AlgEquiv.ext fun y ↦ ?_)
    rw [galoisSubgroupEquiv_apply, absoluteGaloisGroupEquivFixingSubgroup_apply]

/-- **Normal subgroups of `G_L` have the same image in both models**: for a finite `L/K` and a
`K`-embedding `σ : L → Kˢ` with which the embedding `Kᵃˡᵍ → Lᵃˡᵍ` is compatible, Mathlib's
`Field.absoluteGaloisGroup.mapOfAlgebra K L` and `absoluteGaloisGroupExtend K L σ` send every
normal subgroup of `G_L` to the same subgroup of `G_K`. -/
theorem map_absoluteGaloisGroup_mapOfAlgebra_eq_of_normal
    (N : Subgroup (Field.absoluteGaloisGroup L)) [N.Normal] :
    N.map (Field.absoluteGaloisGroup.mapOfAlgebra K L : Field.absoluteGaloisGroup L →*
      Field.absoluteGaloisGroup K) = N.map (absoluteGaloisGroupExtend K L σ) := by
  obtain ⟨_, ⟨m, rfl⟩, hconj⟩ := exists_mem_range_absoluteGaloisGroup_mapOfAlgebra_eq σ hσ
  -- Both maps agree after conjugating by `m` in `G_L`, which preserves `N`.
  have hm (g : Field.absoluteGaloisGroup L) : Field.absoluteGaloisGroup.mapOfAlgebra K L g =
      absoluteGaloisGroupExtend K L σ (m * g * m⁻¹) := by
    rw [hconj, map_mul, map_mul, map_inv]
  ext x
  refine ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨m * g * m⁻¹, Subgroup.Normal.conj_mem g hg m,
    (hm g).symm.trans hgx⟩, fun ⟨g, hg, hgx⟩ ↦ ⟨m⁻¹ * g * m, ‹N.Normal›.conj_mem' g hg m,
    ((hm _).trans ?_).trans hgx⟩⟩
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

end Finite

end MapOfAlgebra

end TauCeti
