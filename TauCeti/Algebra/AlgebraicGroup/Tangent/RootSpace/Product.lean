/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Product.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.LinearAlgebra.Pi.SigmaSingle

/-!
# The adjoint weights of a finite product

Let a diagonalizable group `D(N)` map to a finite product `∏ i, G i` of affine groups with finite
projective cotangent spaces, for example smooth ones. The Lie algebra of the product is the product
of the Lie algebras of the factors, and a tangent vector has weight `χ` exactly when each of its
components has weight `χ` for the action through the projection to the factor.

Suppose that `D(N)` acts on the factor `i` through a homomorphism `D(N) → D(M i)`, given by an
injective map `q i : M i → N`. Then the nontrivial weights of the product are the images `q i α` of
the nontrivial weights `α` of the factors. If moreover the images of different `q i` meet only in
the trivial character, then for a nontrivial character `α` of `D(M i)` only the factor `i`
contributes to the weight `q i α`, so the weight space of the product at `q i α` is that of `G i`
at `α`.

The product of split maximal tori (`TauCeti.SplitMaximalTorus.pi`) is of this form. Its character
lattice is the product of those of the factors, and `q i` extends a character by zero. This gives
the root spaces and the roots of a product. At the trivial character all factors contribute: the
weight space there is the product of those of the factors, and need not come from one factor.

## Main definitions

* `TauCeti.SplitMaximalTorus.adjointWeightSpacePiSingleEquiv`: the root space of a factor is a root
  space of the product.

## Main results

* `BialgHom.mem_adjointWeightSpace_iff_forall_includeFactor`: the weight spaces of a product are
  computed on the factors.
* `TauCeti.adjointWeightSpace_eq_map_dualCotangentMap_projectFactor` and
  `TauCeti.mem_nontrivialAdjointWeights_iff_exists_factor`: the nontrivial weight spaces and weights
  of a product, for a diagonalizable group mapping to it.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_pi_single` and
  `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_pi_iff`: the root spaces and the roots for
  a product of split maximal tori.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIX, §3.
-/

public section

open CategoryTheory CommHopfAlgCat Derivation

universe u v w

namespace TauCeti

section Weight

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι]
  {H : ι → _root_.CommHopfAlgCat.{max u w} R}
  [∀ i, Module.Finite R (Bialgebra.CotangentSpace R (H i))]
  [∀ i, Module.Projective R (Bialgebra.CotangentSpace R (H i))]

/-- **The weight spaces of a product are computed on the factors.** Let a diagonalizable group
`D(M)` map to a finite product of affine groups. A tangent vector of the product has weight `α`
exactly when each of its components has weight `α`, for the action through the projection to the
factor. -/
theorem _root_.BialgHom.mem_adjointWeightSpace_iff_forall_includeFactor {M : Type v} [CommGroup M]
    (π : iteratedTensorProduct.{u, w} R H →ₐc[R] MonoidAlgebra R M) (α : M)
    (x : Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct.{u, w} R H))) :
    x ∈ adjointWeightSpace π α ↔ ∀ i, dualCotangentMap (includeFactor.{u, w} R H i).hom x ∈
      adjointWeightSpace (π.comp (includeFactor.{u, w} R H i).hom) α := by
  refine ⟨fun hx i ↦ BialgHom.dualCotangentMap_mem_adjointWeightSpace _ π α hx, fun hx ↦ ?_⟩
  -- The differentials of the projections commute with the projections onto the weight spaces.
  rw [← Submodule.projection_eq_self_iff (π.isCompl_adjointWeightSpace α)]
  refine _root_.CommHopfAlgCat.dual_cotangentSpace_ext_of_includeFactor fun i ↦ ?_
  rw [← BialgHom.projection_dualCotangentMap, Submodule.projection_eq_self_iff]
  exact hx i

/-! ### Homomorphisms with given components -/

variable {M : ι → Type*} [∀ i, CommGroup (M i)] {N : Type*} [CommGroup N]
  {π : iteratedTensorProduct.{u, w} R H →ₐc[R] MonoidAlgebra R N}
  {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (M i)} {q : ∀ i, M i →* N}

/-- Let `D(N)` act on the factor `i` through a homomorphism `D(N) → D(M)`, given by `q : M → N`. The
embedding of this factor takes tangent vectors of weight `α` to tangent vectors of the product of
weight `q α`. -/
theorem map_dualCotangentMap_projectFactor_adjointWeightSpace_le {i : ι} {M : Type*} [CommGroup M]
    {ρ : H i →ₐc[R] MonoidAlgebra R M} {q : M →* N}
    (hπ : π.comp (includeFactor.{u, w} R H i).hom = (MonoidAlgebra.mapDomainBialgHom R q).comp ρ)
    (α : M) :
    (adjointWeightSpace ρ α).map (dualCotangentMap (projectFactor.{u, w} R H i).hom) ≤
      adjointWeightSpace π (q α) := by
  classical
  rintro _ ⟨y, hy, rfl⟩
  refine (π.mem_adjointWeightSpace_iff_forall_includeFactor _ _).2 fun j ↦ ?_
  rw [_root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor]
  obtain rfl | h := eq_or_ne j i
  · rw [Pi.single_eq_same, hπ, adjointWeightSpace_mapDomainBialgHom_comp]
    exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem rfl hy)
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- **The nontrivial weight spaces of a product**, for a diagonalizable group. Let the homomorphism
`D(N) → ∏ i, G i` with coordinate map `π` have components `D(N) → D(M i) → G i`, given by
homomorphisms `q i : M i → N`. Let `α` be a character of `D(M i)` such that `q i` takes no other
character to `q i α`, and `q i α` is not in the range of `q j` for `j ≠ i`. Then the weight space of
the product at `q i α` is the weight space of `G i` at `α`, embedded by the factor `i`. -/
theorem adjointWeightSpace_eq_map_dualCotangentMap_projectFactor
    (hπ : ∀ i, π.comp (includeFactor.{u, w} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i)) {i : ι} {α : M i}
    (hq : ∀ β, q i β = q i α → β = α) (hd : ∀ j ≠ i, q i α ∉ (q j).range) :
    adjointWeightSpace π (q i α) =
      (adjointWeightSpace (ρ i) α).map (dualCotangentMap (projectFactor.{u, w} R H i).hom) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_)
    (map_dualCotangentMap_projectFactor_adjointWeightSpace_le (hπ i) α)
  have hx (j : ι) := (π.mem_adjointWeightSpace_iff_forall_includeFactor _ x).1 hx j
  simp only [hπ, adjointWeightSpace_mapDomainBialgHom_comp] at hx
  -- The component at `i` has weight `α`, and the components at the other indices vanish.
  have hi : dualCotangentMap (includeFactor.{u, w} R H i).hom x ∈ adjointWeightSpace (ρ i) α := by
    exact (iSup₂_le fun β hβ ↦ (congrArg _ (hq β hβ)).le : _ ≤ adjointWeightSpace (ρ i) α) (hx i)
  have hne (j : ι) (h : j ≠ i) : dualCotangentMap (includeFactor.{u, w} R H j).hom x = 0 := by
    have h0 : ⨆ β ∈ q j ⁻¹' {q i α}, adjointWeightSpace (ρ j) β = ⊥ :=
      iSup₂_eq_bot.2 fun β hβ ↦ (hd j h ⟨β, hβ⟩).elim
    simpa only [h0, Submodule.mem_bot] using hx j
  refine ⟨_, hi, _root_.CommHopfAlgCat.dual_cotangentSpace_ext_of_includeFactor fun j ↦ ?_⟩
  rw [_root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor]
  obtain rfl | h := eq_or_ne j i
  · exact Pi.single_eq_same ..
  · rw [Pi.single_eq_of_ne h, hne j h]

/-- **The nontrivial weights of a product**, for a diagonalizable group. Let the homomorphism
`D(N) → ∏ i, G i` with coordinate map `π` have components `D(N) → D(M i) → G i`, given by
homomorphisms `q i : M i → N` which take the nontrivial weights of `D(M i)` on the Lie algebra of
`G i` to nontrivial characters. The nontrivial weights of `D(N)` on the Lie algebra of the product
are the characters `q i α`, for `α` a nontrivial weight of `D(M i)` on the Lie algebra of `G i`. -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (hπ : ∀ i, π.comp (includeFactor.{u, w} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    (hq : ∀ i, ∀ α ∈ nontrivialAdjointWeights (ρ i), q i α ≠ 1) {χ : N} :
    χ ∈ nontrivialAdjointWeights π ↔ ∃ i, ∃ α ∈ nontrivialAdjointWeights (ρ i), q i α = χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hχ, hbot⟩ := mem_nontrivialAdjointWeights.1 h
    contrapose! hbot
    -- If `χ` is not a weight of any factor, then all components of a weight vector vanish.
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦
      _root_.CommHopfAlgCat.dual_cotangentSpace_ext_of_includeFactor fun i ↦ ?_
    have hxi := (π.mem_adjointWeightSpace_iff_forall_includeFactor χ x).1 hx i
    rw [hπ, adjointWeightSpace_mapDomainBialgHom_comp] at hxi
    rw [map_zero, ← Submodule.mem_bot R]
    refine (iSup₂_le fun α hα ↦ (adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights
      ?_ fun h ↦ hbot i α h hα).le : _ ≤ ⊥) hxi
    rintro rfl
    exact hχ (hα.symm.trans (map_one _))
  · rintro ⟨i, α, h, rfl⟩
    refine mem_nontrivialAdjointWeights.2
      ⟨hq i α h, fun h0 ↦ (mem_nontrivialAdjointWeights.1 h).2 ?_⟩
    have hle := map_dualCotangentMap_projectFactor_adjointWeightSpace_le (hπ i) α
    rw [h0, le_bot_iff] at hle
    exact Submodule.map_injective_of_injective
      (_root_.CommHopfAlgCat.dualCotangentMap_projectFactor_injective R H i)
      (hle.trans (Submodule.map_bot _).symm)

end Weight

namespace SplitMaximalTorus

variable {R : Type u} [CommRing R] {κ : Type*} [Finite κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)]
  [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))]
  {r : κ → ℕ} {n : ℕ} (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

omit [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))] in
private theorem pi_coordinateMap_comp_includeFactor (k : κ) :
    (pi T φ).coordinateMap.hom.comp (includeFactor.{u, u} R H k).hom =
      (MonoidAlgebra.mapDomainBialgHom R (SplitTorus.piInclusion φ k).hom.hom).comp
        (T k).coordinateMap.hom :=
  congrArg CommHopfAlgCat.Hom.hom (includeFactor_pi_coordinateMap T φ k)

/-- **The root spaces of a product.** For a nonzero character `α` of the torus `T k`, the weight
space of the product torus at `α`, extended by zero to the other factors, is the weight space of
`T k` at `α`, embedded by the factor `k`. -/
theorem adjointWeightSpace_pi_single (k : κ) {α : ULift.{u} (Fin (r k)) →₀ ℤ} (hα : α ≠ 0) :
    adjointWeightSpace (pi T φ).coordinateMap.hom (.ofAdd (φ (Pi.single k α))) =
      (adjointWeightSpace (T k).coordinateMap.hom (.ofAdd α)).map
        (dualCotangentMap (projectFactor.{u, u} R H k).hom) :=
  (congrArg (adjointWeightSpace _) (SplitTorus.piInclusion_ofAdd φ k α)).symm.trans <|
    adjointWeightSpace_eq_map_dualCotangentMap_projectFactor
      (α := Multiplicative.ofAdd (α := ULift.{u} (Fin (r k)) →₀ ℤ) α)
      (pi_coordinateMap_comp_includeFactor T φ) (fun _ h ↦ SplitTorus.piInclusion_injective φ k h)
      fun _ h hj ↦ hα <| ofAdd_eq_one.1 <|
        (map_eq_one_iff _ (SplitTorus.piInclusion_injective φ k)).1 <|
          Subgroup.disjoint_def.1 (SplitTorus.pairwise_disjoint_range_piInclusion φ h) hj ⟨_, rfl⟩

/-- **The nontrivial weights of a product** are the nontrivial weights of the factors, extended by
zero. -/
theorem mem_nontrivialAdjointWeights_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    Multiplicative.ofAdd χ ∈ nontrivialAdjointWeights (pi T φ).coordinateMap.hom ↔
      ∃ (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ),
        Multiplicative.ofAdd α ∈ nontrivialAdjointWeights (T k).coordinateMap.hom ∧
          φ (Pi.single k α) = χ := by
  refine (mem_nontrivialAdjointWeights_iff_exists_factor (pi_coordinateMap_comp_includeFactor T φ)
    fun k _ hα ↦ (map_ne_one_iff _ (SplitTorus.piInclusion_injective φ k)).2
      (mem_nontrivialAdjointWeights.1 hα).1).trans (exists_congr fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨(α : Multiplicative (_ →₀ ℤ)), hα, h⟩
    obtain ⟨α, rfl⟩ := Multiplicative.ofAdd.surjective α
    exact ⟨α, hα, Multiplicative.ofAdd.injective
      ((SplitTorus.piInclusion_ofAdd φ k α).symm.trans h)⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨_, hα, SplitTorus.piInclusion_ofAdd φ k α⟩

/-- A character of the factor `k`, extended by zero, is a nontrivial weight of the product exactly
when it is a nontrivial weight of the factor. -/
@[simp↓]
theorem mem_nontrivialAdjointWeights_pi_single_iff (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    Multiplicative.ofAdd (φ (Pi.single k α)) ∈
        nontrivialAdjointWeights (pi T φ).coordinateMap.hom ↔
      Multiplicative.ofAdd α ∈ nontrivialAdjointWeights (T k).coordinateMap.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mem_nontrivialAdjointWeights_pi_iff T φ).2 ⟨k, α, h, rfl⟩⟩
  obtain ⟨j, β, hβ, hα⟩ := (mem_nontrivialAdjointWeights_pi_iff T φ).1 h
  have hβ0 : β ≠ 0 := mt ofAdd_eq_one.2 (mem_nontrivialAdjointWeights.1 hβ).1
  have hα0 : α ≠ 0 := fun h ↦ hβ0 (by simpa [h] using hα)
  cases Pi.injective_sigma_single
    (f := fun k (α : {α : ULift.{u} (Fin (r k)) →₀ ℤ // α ≠ 0}) ↦ α.val)
    (fun _ ↦ Subtype.val_injective) (fun _ α ↦ α.property)
    (a₁ := ⟨j, β, hβ0⟩) (a₂ := ⟨k, α, hα0⟩) (φ.injective hα)
  exact hβ

/-- The embedding of the factor `k` identifies the weight space of `T k` at a nonzero character `α`
with the weight space of the product torus at `α`, extended by zero. -/
noncomputable def adjointWeightSpacePiSingleEquiv (k : κ) {α : ULift.{u} (Fin (r k)) →₀ ℤ}
    (hα : α ≠ 0) :
    adjointWeightSpace (T k).coordinateMap.hom (.ofAdd α) ≃ₗ[R]
      adjointWeightSpace (pi T φ).coordinateMap.hom (.ofAdd (φ (Pi.single k α))) :=
  (Submodule.equivMapOfInjective _
    (_root_.CommHopfAlgCat.dualCotangentMap_projectFactor_injective R H k) _).trans
    (LinearEquiv.ofEq _ _ (adjointWeightSpace_pi_single T φ k hα).symm)

/-- The identification of root spaces is the differential of the embedding of the factor. -/
@[simp]
theorem coe_adjointWeightSpacePiSingleEquiv_apply (k : κ) {α : ULift.{u} (Fin (r k)) →₀ ℤ}
    (hα : α ≠ 0) (x : adjointWeightSpace (T k).coordinateMap.hom (.ofAdd α)) :
    (adjointWeightSpacePiSingleEquiv T φ k hα x :
        Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct.{u, u} R H))) =
      dualCotangentMap (projectFactor.{u, u} R H k).hom x := by
  simp only [adjointWeightSpacePiSingleEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]

/-- The inverse of the identification of root spaces is the differential of the projection to the
factor. -/
@[simp]
theorem coe_adjointWeightSpacePiSingleEquiv_symm_apply (k : κ) {α : ULift.{u} (Fin (r k)) →₀ ℤ}
    (hα : α ≠ 0)
    (y : adjointWeightSpace (pi T φ).coordinateMap.hom (.ofAdd (φ (Pi.single k α)))) :
    ((adjointWeightSpacePiSingleEquiv T φ k hα).symm y :
        Module.Dual R (Bialgebra.CotangentSpace R (H k))) =
      dualCotangentMap (includeFactor.{u, u} R H k).hom y := by
  obtain ⟨x, rfl⟩ := (adjointWeightSpacePiSingleEquiv T φ k hα).surjective y
  rw [LinearEquiv.symm_apply_apply, coe_adjointWeightSpacePiSingleEquiv_apply,
    _root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor,
    Pi.single_eq_same]

end SplitMaximalTorus

end TauCeti
