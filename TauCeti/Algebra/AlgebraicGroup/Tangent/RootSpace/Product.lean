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
components has weight `χ` for the action through the projection to the factor. So the weight space
of the product at `χ` is the sum of those of the factors.

Suppose that `D(N)` acts on the factor `i` through a homomorphism `D(N) → D(M i)`, given by a
homomorphism `q i : M i → N`. Then the nontrivial weights of the product are the nontrivial
characters among the images `q i α` of the nontrivial weights `α` of the factors. If no other weight
of a factor has the image `q i α`, then the weight space of the product at `q i α` is that of `G i`
at `α`. This holds for every nontrivial `α` if the `q i` are injective and the images of different
`q i` meet only in the trivial character.

The product of split maximal tori (`TauCeti.SplitMaximalTorus.pi`) is of this form. Its character
lattice is the product of those of the factors, and `q i` extends a character by zero. This gives
the root spaces and the roots of a product. At the trivial character all factors contribute: the
weight space there is the product of those of the factors, and need not come from one factor.

The nontrivial weights are also determined for a group `G` that is a product through given
projections, with coordinate maps `p i : H i → A` which need not be the standard ones. This applies
to groups that become products only after an extension of the base ring, such as Weil restrictions.
The Weyl groups are compared in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Product`.

## Main definitions

* `TauCeti.SplitMaximalTorus.adjointWeightSpacePiSingleEquiv`: the root space of a factor is a root
  space of the product.

## Main results

* `BialgHom.mem_adjointWeightSpace_iff_forall_includeFactor`: the weight spaces of a product are
  computed on the factors.
* `BialgHom.adjointWeightSpace_eq_iSup_map_projectFactor`: they are the sums of those of the
  factors.
* `TauCeti.adjointWeightSpace_eq_map_dualCotangentMap_projectFactor` and
  `TauCeti.mem_nontrivialAdjointWeights_iff_exists_factor`: the weight space of a product at a
  weight of one factor, and the nontrivial weights, for a diagonalizable group mapping to it.
* `TauCeti.CommHopfAlgCat.mem_nontrivialAdjointWeights_iff_exists_factor`: the nontrivial weights of
  a product given by arbitrary projections, if every `q i` is injective.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_pi_single` and
  `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_pi_iff`: the root spaces and the roots for
  a product of split maximal tori.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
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

/-- **The weight spaces of a product are the sums of those of the factors.** Let a diagonalizable
group `D(M)` map to a finite product of affine groups. The weight space of the product at `α` is the
sum of the weight spaces of the factors at `α`, for the actions through the projections, embedded by
the factors. -/
theorem _root_.BialgHom.adjointWeightSpace_eq_iSup_map_projectFactor {M : Type v} [CommGroup M]
    (π : iteratedTensorProduct.{u, w} R H →ₐc[R] MonoidAlgebra R M) (α : M) :
    adjointWeightSpace π α =
      ⨆ i, (adjointWeightSpace (π.comp (includeFactor.{u, w} R H i).hom) α).map
        (dualCotangentMap (projectFactor.{u, w} R H i).hom) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [← _root_.CommHopfAlgCat.sum_dualCotangentMap_projectFactor_dualCotangentMap_includeFactor x]
    exact Submodule.sum_mem_iSup fun i ↦ Submodule.mem_map_of_mem
      ((π.mem_adjointWeightSpace_iff_forall_includeFactor α x).1 hx i)
  · rintro _ ⟨y, hy, rfl⟩
    refine (π.mem_adjointWeightSpace_iff_forall_includeFactor _ _).2 fun j ↦ ?_
    rw [_root_.CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor]
    obtain rfl | h := eq_or_ne j i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _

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
  rw [π.adjointWeightSpace_eq_iSup_map_projectFactor]
  refine le_iSup_of_le i (Submodule.map_mono ?_)
  rw [hπ, adjointWeightSpace_mapDomainBialgHom_comp]
  exact le_iSup₂_of_le α rfl le_rfl

/-- **The weight space of a product at a weight of one factor**, for a diagonalizable group. Let the
homomorphism `D(N) → ∏ i, G i` with coordinate map `π` have components `D(N) → D(M i) → G i`, given
by homomorphisms `q i : M i → N`. Let `α` be a character of `D(M i)` such that `q i` takes no other
weight of `D(M i)` on the Lie algebra of `G i` to `q i α`, and `q j` takes no weight of `D(M j)` on
the Lie algebra of `G j` to `q i α`, for `j ≠ i`. Then the weight space of the product at `q i α` is
the weight space of `G i` at `α`, embedded by the factor `i`. -/
theorem adjointWeightSpace_eq_map_dualCotangentMap_projectFactor
    (hπ : ∀ i, π.comp (includeFactor.{u, w} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i)) {i : ι} {α : M i}
    (hq : ∀ β, q i β = q i α → adjointWeightSpace (ρ i) β ≠ ⊥ → β = α)
    (hd : ∀ j ≠ i, ∀ β, q j β = q i α → adjointWeightSpace (ρ j) β = ⊥) :
    adjointWeightSpace π (q i α) =
      (adjointWeightSpace (ρ i) α).map (dualCotangentMap (projectFactor.{u, w} R H i).hom) := by
  refine le_antisymm ?_ (map_dualCotangentMap_projectFactor_adjointWeightSpace_le (hπ i) α)
  rw [π.adjointWeightSpace_eq_iSup_map_projectFactor]
  refine iSup_le fun j ↦ ?_
  rw [hπ, adjointWeightSpace_mapDomainBialgHom_comp]
  obtain rfl | h := eq_or_ne j i
  · refine Submodule.map_mono (iSup₂_le fun β hβ ↦ ?_)
    obtain h0 | h0 := eq_or_ne (adjointWeightSpace (ρ j) β) ⊥
    · exact h0.trans_le bot_le
    · exact (congrArg _ (hq β hβ h0)).le
  · exact (Submodule.map_mono (iSup₂_le fun β hβ ↦ (hd j h β hβ).le)).trans
      ((Submodule.map_bot _).trans_le bot_le)

/-- **The nontrivial weights of a product**, for a diagonalizable group. Let the homomorphism
`D(N) → ∏ i, G i` with coordinate map `π` have components `D(N) → D(M i) → G i`, given by
homomorphisms `q i : M i → N`. The nontrivial weights of `D(N)` on the Lie algebra of the product
are the nontrivial characters among the `q i α`, for `α` a nontrivial weight of `D(M i)` on the Lie
algebra of `G i`. -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (hπ : ∀ i, π.comp (includeFactor.{u, w} R H i).hom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i)) {χ : N} :
    χ ∈ nontrivialAdjointWeights π ↔
      χ ≠ 1 ∧ ∃ i, ∃ α ∈ nontrivialAdjointWeights (ρ i), q i α = χ := by
  rw [mem_nontrivialAdjointWeights]
  refine and_congr_right fun hχ ↦ ?_
  simp only [π.adjointWeightSpace_eq_iSup_map_projectFactor, hπ,
    adjointWeightSpace_mapDomainBialgHom_comp, ne_eq, iSup_eq_bot, not_forall,
    (Submodule.map_injective_of_injective
      (_root_.CommHopfAlgCat.dualCotangentMap_projectFactor_injective R H _)).eq_iff'
        (Submodule.map_bot _),
    mem_nontrivialAdjointWeights, Set.mem_preimage, Set.mem_singleton_iff]
  refine exists_congr fun i ↦ exists_congr fun α ↦ ⟨fun ⟨h, h0⟩ ↦ ⟨⟨?_, h0⟩, h⟩,
    fun ⟨⟨_, h0⟩, h⟩ ↦ ⟨h, h0⟩⟩
  rintro rfl
  exact hχ (h.symm.trans (map_one _))

end Weight

/-! ### Products given by arbitrary projections -/

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → _root_.CommHopfAlgCat.{u} R}
  {G : _root_.CommHopfAlgCat.{u} R} (p : ∀ i, H i ⟶ G) [IsIso (iteratedTensorProductDesc R H p)]
  {X : Type*} {Y : ι → Type*} [CommGroup X] [∀ i, CommGroup (Y i)]
  {π : G →ₐc[R] MonoidAlgebra R X} {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (Y i)}
  {q : ∀ i, Y i →* X}
  [Module.Finite R (Bialgebra.CotangentSpace R G)]
  [Module.Projective R (Bialgebra.CotangentSpace R G)]
  [∀ i, Module.Finite R (Bialgebra.CotangentSpace R (H i))]
  [∀ i, Module.Projective R (Bialgebra.CotangentSpace R (H i))]

/-- **The nontrivial adjoint weights of a product are those of the factors**, mapped to `X` by the
homomorphisms `q i : Y i →* X`, if every `q i` is injective. Here `G` is the product of the groups
`G i` through projections with coordinate maps `p i`, and `q i` is the character map of the
projection of `D(X)` to `D(Y i)`. -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (h : ∀ i, π.comp (p i).hom = (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    (hq : ∀ i, Function.Injective (q i)) {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights π ↔
      ∃ i, ∃ α ∈ Derivation.nontrivialAdjointWeights (ρ i), q i α = χ := by
  have hb := _root_.CommHopfAlgCat.bijective_dualCotangentMap_pi p
  simp only [Derivation.mem_nontrivialAdjointWeights]
  constructor
  · rintro ⟨hχ, hv⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hv
    obtain ⟨i, hi⟩ : ∃ i, Derivation.dualCotangentMap (p i).hom v ≠ 0 := by
      by_contra! hc
      exact hv0 (hb.injective (funext fun i ↦ by simpa using hc i))
    have hw := (p i).hom.dualCotangentMap_mem_adjointWeightSpace π χ hv
    rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp] at hw
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m ≠ ⊥ := by
      by_contra! hc
      have h0 : ⨆ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m = ⊥ :=
        iSup₂_eq_bot.mpr hc
      exact hi (by rwa [h0, Submodule.mem_bot] at hw)
    exact ⟨i, m, ⟨fun h1 ↦ hχ (by rw [← hm, h1, map_one]), hm0⟩, hm⟩
  · rintro ⟨i, α, ⟨hα, hv⟩, rfl⟩
    refine ⟨(map_ne_one_iff _ (hq i)).mpr hα, fun h0 ↦ ?_⟩
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hv
    classical
    obtain ⟨v, hv⟩ := hb.surjective (Pi.single i y)
    have hv' : Derivation.dualCotangentMap (p i).hom v = y := by simpa using congrFun hv i
    have hy' : y ∈ Derivation.adjointWeightSpace (π.comp (p i).hom) (q i α) := by
      rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
      exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem rfl hy)
    have hz := (p i).hom.projection_dualCotangentMap π (q i α) v
    rw [hv', Submodule.projection_apply_of_mem_left _ hy'] at hz
    refine hy0 (hz.trans ?_)
    have h1 := Submodule.projection_apply_mem (π.isCompl_adjointWeightSpace (q i α)) v
    exact (congrArg _ ((Submodule.mem_bot R).mp (h0.le h1))).trans (map_zero _)

end CommHopfAlgCat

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
        (T k).coordinateMap.hom := by
  rw [← CommHopfAlgCat.hom_comp, includeFactor_pi_coordinateMap, CommHopfAlgCat.hom_comp]
  -- `toBialgHom_coordinateMap` is stated through the `toBialgHom` abbreviation.
  exact congrArg (BialgHom.comp · _) (DiagonalizableGroup.toBialgHom_coordinateMap R _)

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
      (pi_coordinateMap_comp_includeFactor T φ) (fun _ h _ ↦ SplitTorus.piInclusion_injective φ k h)
      fun _ h β hβ ↦ (hα <| ofAdd_eq_one.1 <|
        (map_eq_one_iff _ (SplitTorus.piInclusion_injective φ k)).1 <| Subgroup.disjoint_def.1
          (SplitTorus.pairwise_disjoint_range_piInclusion φ h) ⟨β, hβ⟩ ⟨_, rfl⟩).elim

/-- **The nontrivial weights of a product** are the nontrivial weights of the factors, extended by
zero. -/
theorem mem_nontrivialAdjointWeights_pi_iff {χ : ULift.{u} (Fin n) →₀ ℤ} :
    Multiplicative.ofAdd χ ∈ nontrivialAdjointWeights (pi T φ).coordinateMap.hom ↔
      ∃ (k : κ) (α : ULift.{u} (Fin (r k)) →₀ ℤ),
        Multiplicative.ofAdd α ∈ nontrivialAdjointWeights (T k).coordinateMap.hom ∧
          φ (Pi.single k α) = χ := by
  refine (mem_nontrivialAdjointWeights_iff_exists_factor
    (pi_coordinateMap_comp_includeFactor T φ)).trans <| (and_iff_right_of_imp ?_).trans
      (exists_congr fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨k, α, hα, h⟩
    exact h ▸ (map_ne_one_iff _ (SplitTorus.piInclusion_injective φ k)).2
      (mem_nontrivialAdjointWeights.1 hα).1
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
