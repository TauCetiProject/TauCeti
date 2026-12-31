/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic
public import TauCeti.Algebra.Lie.Hom
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Iso
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Uniqueness

/-!
# Functoriality in the Cartan realization

A linear map preserving simple coroots and pulling back the simple roots induces a Lie
homomorphism between the full presented Kac–Moody algebras. The construction preserves identities
and composition. A surjective realization morphism induces a surjection, and a bijective one
induces a Lie isomorphism, with the prescribed formulas on every Cartan vector and Chevalley
generator. In particular, transporting a realization along a linear equivalence transports its
presented algebra along a Lie equivalence.

Data in a Lie algebra satisfying the relations of a realization `S` also pull back along a linear
map of Cartan spaces that matches the simple coroots and the simple roots of `R` with some of those
of `S` (`TauCeti.KacMoody.SatisfiesRelations.comp_linearMap`), in particular along an isomorphism
`R ≅ S` that may renumber the nodes (`TauCeti.KacMoody.SatisfiesRelations.comp_iso`).

These maps retain the whole Cartan space, including extra central directions; they do not
replace it by the span of the simple coroots. For realizations of one matrix, the construction
applies to arbitrary integer matrices over any field. Renumbering the nodes compares two integer
matrices through their images in the field, so it is stated in characteristic zero.

Reference: V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.1–1.3.
-/

public section

namespace TauCeti.KacMoody

variable {I K H H' H'' : Type*} [Field K]
  [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
  [AddCommGroup H''] [Module K H''] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (A.map (Int.cast : ℤ → K)) H'}
  {T : CartanRealization (A.map (Int.cast : ℤ → K)) H''}

private theorem mapRelations (f : CartanRealization.Hom R S) :
    SatisfiesRelations R ((cartanElement S).comp f.toLinearMap)
      (positiveGenerator S) (negativeGenerator S) where
  lie_cartan_cartan _ _ := by simp
  lie_cartan_positive _ _ := by simp
  lie_cartan_negative _ _ := by simp
  lie_positive_negative_self _ := by simp
  lie_positive_negative_of_ne _ _ hij := lie_positiveGenerator_negativeGenerator_of_ne S hij
  serre_positive := ad_pow_lie_positiveGenerator_positiveGenerator S
  serre_negative := ad_pow_lie_negativeGenerator_negativeGenerator S

/-- The Lie homomorphism induced by a morphism of the full Cartan realizations. -/
noncomputable def map (f : CartanRealization.Hom R S) :
    PresentedLieAlgebra R →ₗ⁅K⁆ PresentedLieAlgebra S :=
  lift (mapRelations f)

/-- The induced map applies the realization morphism to each Cartan vector. -/
@[simp]
theorem map_cartanElement (f : CartanRealization.Hom R S) (h : H) :
    map f (cartanElement R h) = cartanElement S (f.toLinearMap h) := by
  simp [map]

/-- The induced map preserves the raising generators. -/
@[simp]
theorem map_positiveGenerator (f : CartanRealization.Hom R S) (i : I) :
    map f (positiveGenerator R i) = positiveGenerator S i := by
  simp [map]

/-- The induced map preserves the lowering generators. -/
@[simp]
theorem map_negativeGenerator (f : CartanRealization.Hom R S) (i : I) :
    map f (negativeGenerator R i) = negativeGenerator S i := by
  simp [map]

/-- The identity realization morphism induces the identity Lie homomorphism. -/
@[simp]
theorem map_id : map (CartanRealization.Hom.id R) = LieHom.id := by
  apply hom_ext <;> intro x <;> simp

/-- The induced Lie homomorphisms respect composition. -/
@[simp]
theorem map_comp (g : CartanRealization.Hom S T) (f : CartanRealization.Hom R S) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext <;> intro x <;> simp

/-- A surjective map of realizations induces a surjective map of presented Lie algebras. -/
theorem map_surjective (f : CartanRealization.Hom R S)
    (hf : Function.Surjective f.toLinearMap) : Function.Surjective (map f) := by
  rw [← LieHom.range_eq_top]
  apply top_unique
  rw [← lieSpan_generators_eq_top S, LieSubalgebra.lieSpan_le]
  rintro x ((⟨h, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨h, rfl⟩ := hf h
    exact ⟨cartanElement R h, map_cartanElement f h⟩
  · exact ⟨positiveGenerator R i, map_positiveGenerator f i⟩
  · exact ⟨negativeGenerator R i, map_negativeGenerator f i⟩

/-- A bijective morphism of realizations induces an isomorphism of the presented Lie algebras. -/
noncomputable def mapEquiv (f : CartanRealization.Hom R S)
    (hf : Function.Bijective f.toLinearMap) :
    PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra S :=
  LieEquiv.ofLieHoms (map f) (map (f.inverse hf))
    (by rw [← map_comp, f.inverse_comp, map_id])
    (by rw [← map_comp, f.comp_inverse, map_id])

@[simp]
theorem mapEquiv_apply (f : CartanRealization.Hom R S)
    (hf : Function.Bijective f.toLinearMap) (x : PresentedLieAlgebra R) :
    mapEquiv f hf x = map f x := by
  simp [mapEquiv]

@[simp]
theorem mapEquiv_symm_apply (f : CartanRealization.Hom R S)
    (hf : Function.Bijective f.toLinearMap) (x : PresentedLieAlgebra S) :
    (mapEquiv f hf).symm x = map (f.inverse hf) x := by
  simp [mapEquiv]

/-- Transporting the Cartan realization transports the full presented algebra. -/
noncomputable def realizationEquiv (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
    (e : H ≃ₗ[K] H') : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra (R.map e) :=
  mapEquiv (CartanRealization.Hom.ofMap R e) (by simpa using e.bijective)

@[simp]
theorem realizationEquiv_cartanElement
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (h : H) :
    realizationEquiv R e (cartanElement R h) = cartanElement (R.map e) (e h) := by
  simp [realizationEquiv]

@[simp]
theorem realizationEquiv_positiveGenerator
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (i : I) :
    realizationEquiv R e (positiveGenerator R i) = positiveGenerator (R.map e) i := by
  simp [realizationEquiv]

@[simp]
theorem realizationEquiv_negativeGenerator
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (i : I) :
    realizationEquiv R e (negativeGenerator R i) = negativeGenerator (R.map e) i := by
  simp [realizationEquiv]

/-- The inverse transport applies the inverse linear equivalence on Cartan vectors. -/
@[simp]
theorem realizationEquiv_symm_cartanElement
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (h : H') :
    (realizationEquiv R e).symm (cartanElement (R.map e) h) = cartanElement R (e.symm h) := by
  apply (realizationEquiv R e).injective
  simp

@[simp]
theorem realizationEquiv_symm_positiveGenerator
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (i : I) :
    (realizationEquiv R e).symm (positiveGenerator (R.map e) i) = positiveGenerator R i := by
  apply (realizationEquiv R e).injective
  simp

@[simp]
theorem realizationEquiv_symm_negativeGenerator
    (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (e : H ≃ₗ[K] H') (i : I) :
    (realizationEquiv R e).symm (negativeGenerator (R.map e) i) = negativeGenerator R i := by
  apply (realizationEquiv R e).injective
  simp

/-- Minimal realizations of the same matrix have isomorphic presented Lie algebras,
compatibly with the Cartan space and the raising and lowering generators. The compatible
isomorphism is not asserted to be unique. -/
theorem exists_lieEquiv_of_isMinimal [Fintype I] (hR : R.IsMinimal) (hS : S.IsMinimal) :
    ∃ (e : H ≃ₗ[K] H') (g : PresentedLieAlgebra R ≃ₗ⁅K⁆ PresentedLieAlgebra S),
      (∀ i, e (R.coroot i) = S.coroot i) ∧
      (∀ i h, S.root i (e h) = R.root i h) ∧
      (∀ h, g (cartanElement R h) = cartanElement S (e h)) ∧
      (∀ i, g (positiveGenerator R i) = positiveGenerator S i) ∧
      (∀ i, g (negativeGenerator R i) = negativeGenerator S i) := by
  obtain ⟨e, he⟩ := hR.exists_map_eq hS
  subst S
  refine ⟨e, realizationEquiv R e, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp

section Iso

variable {J L : Type*} [CharZero K] [LieRing L] [LieAlgebra K L] {B : Matrix J J ℤ}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'} {φ : H' →ₗ[K] L} {E F : J → L}

/-- **Pullback of relations along a map of Cartan spaces.** Let `ψ` be a linear map between the
spaces of two realizations `R` and `S`, and `σ` a map of the nodes, such that `ψ` sends the simple
coroot `i` to the simple coroot `σ i` and pulls the simple root `σ i` back to the simple root `i`.
Then data satisfying the relations of `S` pull back to data satisfying the relations of `R`. The map
`ψ` need not be injective, and `σ` need not be surjective. -/
theorem SatisfiesRelations.comp_linearMap (h : SatisfiesRelations S φ E F) {ψ : H →ₗ[K] H'}
    {σ : I → J} (hcoroot : ∀ i, ψ (R.coroot i) = S.coroot (σ i))
    (hroot : ∀ i x, S.root (σ i) (ψ x) = R.root i x) :
    SatisfiesRelations R (φ ∘ₗ ψ) (E ∘ σ) (F ∘ σ) := by
  -- The simple roots of `R` are distinct, so they determine the node.
  have hσ : Function.Injective σ := fun i j hij ↦ R.root_linearIndependent.injective <|
    LinearMap.ext fun x ↦ by rw [← hroot, hij, hroot]
  have hAB (i j : I) : B (σ i) (σ j) = A i j := by
    have hij := S.root_coroot (σ i) (σ j)
    rw [← hcoroot, hroot, R.root_coroot] at hij
    simpa using hij.symm
  exact {
    lie_cartan_cartan x y := by simp [h.lie_cartan_cartan]
    lie_cartan_positive x j := by simp [h.lie_cartan_positive, hroot]
    lie_cartan_negative x j := by simp [h.lie_cartan_negative, hroot]
    lie_positive_negative_self i := by simp [h.lie_positive_negative_self, hcoroot]
    lie_positive_negative_of_ne i j hij := h.lie_positive_negative_of_ne _ _ (hσ.ne hij)
    serre_positive i j := hAB i j ▸ h.serre_positive _ _
    serre_negative i j := hAB i j ▸ h.serre_negative _ _ }

/-- Data satisfying the relations of a realization `S` pull back along an isomorphism `R ≅ S`,
renumbering the raising and lowering families, to data satisfying the relations of `R`. -/
theorem SatisfiesRelations.comp_iso (h : SatisfiesRelations S φ E F) (e : R.Iso S) :
    SatisfiesRelations R (φ ∘ₗ e.toLinearEquiv) (E ∘ e.indexEquiv) (F ∘ e.indexEquiv) :=
  h.comp_linearMap (by simp) (by simp)

end Iso

end TauCeti.KacMoody
