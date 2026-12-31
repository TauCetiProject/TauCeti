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

/-!
# The adjoint weights of a finite product

Let a diagonalizable group `D(N)` map to a finite product `∏ i, G i` of affine groups with finite
projective cotangent spaces, for example smooth ones. The Lie algebra of the product is the product
of the Lie algebras of the factors, and a tangent vector has weight `χ` exactly when each of its
components has weight `χ` for the action through the projection to the factor.

Suppose that `D(N)` acts on the factor `i` through a homomorphism `D(N) → D(M i)`, given by an
injective map `q i : M i → N`, and that the images of different `q i` meet only in the trivial
character. For a nontrivial character `α` of `D(M i)` only the factor `i` contributes to the weight
`q i α`. So the weight space of the product at `q i α` is that of `G i` at `α`, and the nontrivial
weights of the product are those of the factors.

The product of split maximal tori (`TauCeti.SplitMaximalTorus.pi`) is of this form. Its character
lattice is the product of those of the factors, and `q i` extends a character by zero. This gives
the root spaces and the roots of a product. At the trivial character all factors contribute, so the
weight space there is not that of one factor.

## Main definitions

* `TauCeti.SplitMaximalTorus.adjointWeightSpacePiSingleEquiv`: the root space of a factor is a root
  space of the product.

## Main results

* `BialgHom.mem_adjointWeightSpace_iff_forall_includeFactor`: the weight spaces of a product are
  computed on the factors.
* `TauCeti.adjointWeightSpace_eq_map_dualCotangentMap_projectFactor` and
  `TauCeti.mem_nontrivialAdjointWeights_iff_exists_factor`: the nontrivial weight spaces and weights
  of a product of diagonalizable groups.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_pi_single` and
  `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_pi_iff`: the root spaces and the roots for
  a product of split maximal tori.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIX, §3.
-/

public section

open CategoryTheory CommHopfAlgCat Derivation

universe u v

namespace TauCeti

section Weight

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → _root_.CommHopfAlgCat.{u} R}
  [∀ i, Module.Finite R (Bialgebra.CotangentSpace R (H i))]
  [∀ i, Module.Projective R (Bialgebra.CotangentSpace R (H i))]

/-- **The weight spaces of a product are computed on the factors.** Let a diagonalizable group
`D(M)` map to a finite product of affine groups. A tangent vector of the product has weight `α`
exactly when each of its components has weight `α`, for the action through the projection to the
factor. -/
theorem _root_.BialgHom.mem_adjointWeightSpace_iff_forall_includeFactor {M : Type v} [CommGroup M]
    (π : iteratedTensorProduct.{u, u} R H →ₐc[R] MonoidAlgebra R M) (α : M)
    (x : Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct.{u, u} R H))) :
    x ∈ adjointWeightSpace π α ↔ ∀ i, dualCotangentMap (includeFactor.{u, u} R H i).hom x ∈
      adjointWeightSpace (π.comp (includeFactor.{u, u} R H i).hom) α := by
  refine ⟨fun hx i ↦ BialgHom.dualCotangentMap_mem_adjointWeightSpace _ π α hx, fun hx ↦ ?_⟩
  -- The differentials of the projections commute with the projections onto the weight spaces.
  rw [← Submodule.projection_eq_self_iff (π.isCompl_adjointWeightSpace α)]
  refine _root_.CommHopfAlgCat.dualCotangentMap_ext_of_includeFactor fun i ↦ ?_
  rw [← BialgHom.projection_dualCotangentMap, Submodule.projection_eq_self_iff]
  exact hx i

/-! ### Products of homomorphisms from diagonalizable groups -/

variable {M : ι → Type*} [∀ i, CommGroup (M i)] {N : Type*} [CommGroup N]
  {π : iteratedTensorProduct.{u, u} R H →ₐc[R] MonoidAlgebra R N}
  {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (M i)} {q : ∀ i, M i →* N}

/-- The embedding of the factor `i` takes tangent vectors of weight `α` to tangent vectors of the
product of weight `q i α`. -/
theorem map_dualCotangentMap_projectFactor_adjointWeightSpace_le
    (hπ : ∀ i, π.comp (includeFactor.{u, u} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i)) (i : ι) (α : M i) :
    (adjointWeightSpace (ρ i) α).map (dualCotangentMap (projectFactor.{u, u} R H i).hom) ≤
      adjointWeightSpace π (q i α) := by
  classical
  rintro _ ⟨y, hy, rfl⟩
  refine (π.mem_adjointWeightSpace_iff_forall_includeFactor _ _).2 fun j ↦ ?_
  rw [_root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor]
  obtain rfl | h := eq_or_ne j i
  · rw [Pi.single_eq_same, hπ, adjointWeightSpace_mapDomainBialgHom_comp]
    exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem rfl hy)
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- **The nontrivial weight spaces of a product of diagonalizable groups.** Let the homomorphism
`D(N) → ∏ i, G i` with coordinate map `π` have components `D(N) → D(M i) → G i`, given by
homomorphisms `q i : M i → N`. Suppose that `q i` is injective and that its range meets those of the
other `q j` only in the trivial character. For a nontrivial character `α` of `D(M i)`, the weight
space of the product at `q i α` is the weight space of `G i` at `α`, embedded by the factor `i`. -/
theorem adjointWeightSpace_eq_map_dualCotangentMap_projectFactor
    (hπ : ∀ i, π.comp (includeFactor.{u, u} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i)) {i : ι}
    (hq : Function.Injective (q i)) (hd : ∀ j ≠ i, Disjoint (q j).range (q i).range)
    {α : M i} (hα : α ≠ 1) :
    adjointWeightSpace π (q i α) =
      (adjointWeightSpace (ρ i) α).map (dualCotangentMap (projectFactor.{u, u} R H i).hom) := by
  classical
  refine le_antisymm (fun x hx ↦ ?_)
    (map_dualCotangentMap_projectFactor_adjointWeightSpace_le hπ i α)
  have hx (j : ι) := (π.mem_adjointWeightSpace_iff_forall_includeFactor _ x).1 hx j
  simp only [hπ, adjointWeightSpace_mapDomainBialgHom_comp] at hx
  -- The component at `i` has weight `α`, and the components at the other indices vanish.
  have hi : dualCotangentMap (includeFactor.{u, u} R H i).hom x ∈ adjointWeightSpace (ρ i) α := by
    simpa [hq.eq_iff] using hx i
  have hne (j : ι) (h : j ≠ i) : dualCotangentMap (includeFactor.{u, u} R H j).hom x = 0 := by
    have h0 : ⨆ β ∈ q j ⁻¹' {q i α}, adjointWeightSpace (ρ j) β = ⊥ :=
      iSup₂_eq_bot.2 fun β hβ ↦
        (hα ((map_eq_one_iff _ hq).1 ((hd j h).le_bot ⟨⟨β, hβ⟩, α, rfl⟩))).elim
    simpa only [h0, Submodule.mem_bot] using hx j
  refine ⟨_, hi, _root_.CommHopfAlgCat.dualCotangentMap_ext_of_includeFactor fun j ↦ ?_⟩
  rw [_root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor]
  obtain rfl | h := eq_or_ne j i
  · exact Pi.single_eq_same ..
  · rw [Pi.single_eq_of_ne h, hne j h]

/-- **The nontrivial weights of a product of diagonalizable groups** on the Lie algebra of a product
are the nontrivial weights of the factors. -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (hπ : ∀ i, π.comp (includeFactor.{u, u} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    (hq : ∀ i, Function.Injective (q i)) {χ : N} :
    χ ∈ nontrivialAdjointWeights π ↔ ∃ i, ∃ α ∈ nontrivialAdjointWeights (ρ i), q i α = χ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hχ, hbot⟩ := mem_nontrivialAdjointWeights.1 h
    contrapose! hbot
    -- If `χ` is not a weight of any factor, then all components of a weight vector vanish.
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦
      _root_.CommHopfAlgCat.dualCotangentMap_ext_of_includeFactor fun i ↦ ?_
    have hxi := (π.mem_adjointWeightSpace_iff_forall_includeFactor χ x).1 hx i
    rw [hπ, adjointWeightSpace_mapDomainBialgHom_comp] at hxi
    rw [map_zero, ← Submodule.mem_bot R]
    refine (iSup₂_le fun α hα ↦ (adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights
      ?_ fun h ↦ hbot i α h hα).le : _ ≤ ⊥) hxi
    rintro rfl
    exact hχ (hα.symm.trans (map_one _))
  · rintro ⟨i, α, h, rfl⟩
    obtain ⟨hα, hbot⟩ := mem_nontrivialAdjointWeights.1 h
    refine mem_nontrivialAdjointWeights.2 ⟨(map_ne_one_iff _ (hq i)).2 hα, fun h0 ↦ hbot ?_⟩
    have hle := map_dualCotangentMap_projectFactor_adjointWeightSpace_le hπ i α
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

/-- The inclusion of the character lattice of the factor `k`, written multiplicatively. -/
private noncomputable def factorCharacter (k : κ) :
    Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ) :=
  AddMonoidHom.toMultiplicative
    (φ.toAddMonoidHom.comp (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k))

omit [Finite κ] in
private theorem factorCharacter_ofAdd (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    factorCharacter φ k (.ofAdd α) = .ofAdd (φ (Pi.single k α)) :=
  rfl

omit [Finite κ] in
private theorem factorCharacter_injective (k : κ) : Function.Injective (factorCharacter φ k) :=
  fun _ _ h ↦ congrArg Multiplicative.ofAdd
    (Pi.single_injective k (φ.injective (congrArg Multiplicative.toAdd h)))

omit [Finite κ] in
private theorem disjoint_range_factorCharacter :
    Pairwise fun j k ↦ Disjoint (factorCharacter φ j).range (factorCharacter φ k).range := by
  refine fun j k h ↦ Subgroup.disjoint_def.2 ?_
  rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩
  obtain ⟨α, rfl⟩ := Multiplicative.ofAdd.surjective α
  obtain ⟨β, rfl⟩ := Multiplicative.ofAdd.surjective β
  rw [factorCharacter_ofAdd, factorCharacter_ofAdd] at hβ
  have := congrFun (φ.injective (Multiplicative.ofAdd.injective hβ)) j
  rw [Pi.single_eq_of_ne h, Pi.single_eq_same] at this
  rw [← this, ofAdd_zero, map_one]

omit [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))] in
private theorem pi_coordinateMap_comp_includeFactor (k : κ) :
    (pi T φ).coordinateMap.hom.comp (includeFactor.{u, u} R H k).hom =
      (MonoidAlgebra.mapDomainBialgHom R (factorCharacter φ k)).comp (T k).coordinateMap.hom := by
  have h : (SplitTorus.piInclusion φ k).hom.hom = factorCharacter φ k :=
    MonoidHom.ext fun α ↦ SplitTorus.piInclusion_ofAdd φ k α.toAdd
  exact h ▸ congrArg CommHopfAlgCat.Hom.hom (includeFactor_pi_coordinateMap T φ k)

/-- **The root spaces of a product.** For a nonzero character `α` of the torus `T k`, the weight
space of the product torus at `α`, extended by zero to the other factors, is the weight space of
`T k` at `α`, embedded by the factor `k`. -/
theorem adjointWeightSpace_pi_single (k : κ) {α : ULift.{u} (Fin (r k)) →₀ ℤ} (hα : α ≠ 0) :
    adjointWeightSpace (pi T φ).coordinateMap.hom (.ofAdd (φ (Pi.single k α))) =
      (adjointWeightSpace (T k).coordinateMap.hom (.ofAdd α)).map
        (dualCotangentMap (projectFactor.{u, u} R H k).hom) :=
  adjointWeightSpace_eq_map_dualCotangentMap_projectFactor
    (pi_coordinateMap_comp_includeFactor T φ) (factorCharacter_injective φ k)
    (fun _ h ↦ disjoint_range_factorCharacter φ h)
    (α := Multiplicative.ofAdd (α := ULift.{u} (Fin (r k)) →₀ ℤ) α) (mt ofAdd_eq_one.1 hα)

/-- **The nontrivial weights of a product** are the nontrivial weights of the factors, extended by
zero. -/
theorem mem_nontrivialAdjointWeights_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    Multiplicative.ofAdd χ ∈ nontrivialAdjointWeights (pi T φ).coordinateMap.hom ↔
      ∃ (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ),
        Multiplicative.ofAdd α ∈ nontrivialAdjointWeights (T k).coordinateMap.hom ∧
          φ (Pi.single k α) = χ :=
  mem_nontrivialAdjointWeights_iff_exists_factor (pi_coordinateMap_comp_includeFactor T φ)
    (factorCharacter_injective φ)

/-- A character of the factor `k`, extended by zero, is a nontrivial weight of the product exactly
when it is a nontrivial weight of the factor. -/
theorem mem_nontrivialAdjointWeights_pi_single_iff (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ) :
    Multiplicative.ofAdd (φ (Pi.single k α)) ∈
        nontrivialAdjointWeights (pi T φ).coordinateMap.hom ↔
      Multiplicative.ofAdd α ∈ nontrivialAdjointWeights (T k).coordinateMap.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mem_nontrivialAdjointWeights_pi_iff T φ).2 ⟨k, α, h, rfl⟩⟩
  obtain ⟨j, β, hβ, hα⟩ := (mem_nontrivialAdjointWeights_pi_iff T φ).1 h
  have hα := φ.injective hα
  obtain rfl | hj := eq_or_ne j k
  · rwa [← Pi.single_injective j hα]
  · have h0 := congrFun hα j
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hj] at h0
    exact ((mem_nontrivialAdjointWeights.1 hβ).1 (ofAdd_eq_one.2 h0)).elim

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
      dualCotangentMap (projectFactor.{u, u} R H k).hom x :=
  (rfl)

end SplitMaximalTorus

end TauCeti
