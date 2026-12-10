/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Galois groups of a tower as fixing subgroups, transported along an isomorphism

Let `Ω / K / F` be a tower of fields with `Ω` algebraic over `F`, and let `ι : Ω ≃ₐ[F] Ω'` be an
isomorphism of extensions of `F`. Restricting scalars from `K` to `F` and then conjugating by `ι`,
`σ ↦ ι ∘ σ ∘ ι⁻¹`, identifies `Gal(Ω/K)` with the subgroup of `Gal(Ω'/F)` fixing the image `ι(K)`
of `K`, as topological groups (`AlgEquiv.restrictScalarsAutCongr`). Composed with
`IntermediateField.fixingSubgroupContinuousMulEquiv` it identifies `Gal(Ω/K)` with `Gal(Ω'/ι(K))`.

The main case is the absolute Galois group `G_K = Gal(AlgebraicClosure K / K)` of an algebraic
extension `K/F`. Then `AlgebraicClosure K` is an algebraic closure of `F`, so for every algebraic
closure `Ω'` of `F` there is an `F`-isomorphism `ι : AlgebraicClosure K ≃ₐ[F] Ω'`
(`IsAlgClosure.equiv`), and `ι.restrictScalarsAutCongr K` realizes `G_K` as the subgroup of
`Gal(Ω'/F)` fixing the copy `ι(K)` of `K` in `Ω'`. For `F = ℚ_[p]`, `Ω' = PadicAlgCl p` and `K` a
finite extension of `ℚ_[p]`, this is the model of `G_K` inside `Gal(PadicAlgCl p / ℚ_[p])` through
which `G_K` acts on `PadicAlgCl p` and on its completion `ℂ_p`. The model of `σ ∈ Gal(Ω/K)` has
the same `p`-adic cyclotomic character as `σ`
(`TauCeti.cyclotomicCharacter_restrictScalarsAutCongr`); for `Ω = AlgebraicClosure K` this is
`TauCeti.localCyclotomicCharacter p K σ`.

The model is determined by `ι` up to conjugation in `Gal(Ω'/F)`, and not better. Two isomorphisms
`ι, ι' : Ω ≃ₐ[F] Ω'` differ by `g = ι' ∘ ι⁻¹ ∈ Gal(Ω'/F)`, which conjugates the model for `ι` into
the model for `ι'` (`AlgEquiv.coe_restrictScalarsAutCongr_eq_conj`) and carries `ι(K)` to `ι'(K)`
(`AlgHom.map_fieldRange`). When `K/F` is normal, `ι(K)` does not depend on `ι`
(`IntermediateField.normalClosure_eq_fieldRange`); for `K = F` it is `⊥`, so the model is all of
`Gal(Ω'/F)` (`AlgHom.fieldRange_eq_bot`).

For `ι` the identity of `Ω`, the underlying group isomorphism is restriction of scalars onto the
subgroup fixing `K`, which is `TauCeti.algEquivEquivEmbeddingSubgroup`; what is added here is the
transport along `ι` and the topology.

## Main definitions

* `AlgEquiv.restrictScalarsAutCongr K ι`: the isomorphism of topological groups from `Gal(Ω/K)` to
  the subgroup of `Gal(Ω'/F)` fixing `ι(K)`, sending `σ` to `ι ∘ σ ∘ ι⁻¹`.

## Main results

* `AlgEquiv.restrictScalarsAutCongr_apply_apply`, `AlgEquiv.restrictScalarsAutCongr_symm_apply`:
  the model and its inverse are conjugation by `ι` and by `ι⁻¹`.
* `AlgEquiv.coe_restrictScalarsAutCongr_eq_conj`: the models for two isomorphisms `ι` and `ι'`
  are conjugate by `ι' ∘ ι⁻¹`.
* `AlgHom.fieldRange_eq_bot`: an `F`-algebra map out of `F` has image `⊥`; so for `K = F` the
  model is all of `Gal(Ω'/F)`.
* `TauCeti.cyclotomicCharacter_restrictScalarsAutCongr`: the model preserves the `p`-adic cyclotomic
  character.
-/

public section

namespace AlgEquiv

variable {F : Type*} (K : Type*) {Ω Ω' : Type*} [Field F] [Field K] [Field Ω] [Field Ω']
  [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra F Ω']

/-- An automorphism of `Ω/K`, viewed over `F` and conjugated by `ι : Ω ≃ₐ[F] Ω'`, fixes the image
`ι(K)` of `K` in `Ω'`. -/
theorem autCongr_restrictScalars_mem_fixingSubgroup (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    ι.autCongr (σ.restrictScalars F) ∈
      ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  simp

/-- The automorphism `ι⁻¹ ∘ τ ∘ ι` of `Ω/K`, for an automorphism `τ` of `Ω'/F` fixing `ι(K)`. -/
private def ofMemFixingSubgroup (ι : Ω ≃ₐ[F] Ω') (τ : Gal(Ω'/F))
    (hτ : τ ∈ ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup) :
    Gal(Ω/K) :=
  AlgEquiv.ofCommutes (ι.symm.autCongr τ).toRingEquiv fun x ↦ by
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ (ι (algebraMap K Ω x))
      (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    simp [hx]

private theorem ofMemFixingSubgroup_apply (ι : Ω ≃ₐ[F] Ω') (τ : Gal(Ω'/F))
    (hτ : τ ∈ ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup)
    (x : Ω) : ofMemFixingSubgroup K ι τ hτ x = ι.symm (τ (ι x)) :=
  (rfl)

variable [Algebra.IsAlgebraic F Ω]

/-- **`Gal(Ω/K)` as the subgroup of `Gal(Ω'/F)` fixing `ι(K)`.** For a tower `Ω / K / F` with `Ω`
algebraic over `F` and an isomorphism `ι : Ω ≃ₐ[F] Ω'`, the map `σ ↦ ι ∘ σ ∘ ι⁻¹` is an
isomorphism of topological groups from `Gal(Ω/K)` onto the subgroup of `Gal(Ω'/F)` fixing the
image of `K` under `ι`. For `Ω = AlgebraicClosure K` it realizes the absolute Galois group of `K`
inside `Gal(Ω'/F)`, for any algebraic closure `Ω'` of `F`. -/
def restrictScalarsAutCongr (ι : Ω ≃ₐ[F] Ω') :
    Gal(Ω/K) ≃ₜ*
      ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup where
  toFun σ := ⟨ι.autCongr (σ.restrictScalars F), autCongr_restrictScalars_mem_fixingSubgroup K ι σ⟩
  invFun τ := ofMemFixingSubgroup K ι τ τ.property
  left_inv σ := by ext x; simp [ofMemFixingSubgroup_apply]
  right_inv τ := by ext x; simp [ofMemFixingSubgroup_apply]
  map_mul' σ τ := by ext x; simp
  continuous_toFun := (ι.continuous_autCongr.comp (continuous_restrictScalarsHom F K Ω)).subtype_mk
    (autCongr_restrictScalars_mem_fixingSubgroup K ι)
  continuous_invFun := (isEmbedding_restrictScalarsHom F K Ω).continuous_iff.2 <|
    (ι.symm.continuous_autCongr.comp continuous_subtypeVal).congr fun τ ↦ by
      ext x; simp [ofMemFixingSubgroup_apply]

/-- `ι.restrictScalarsAutCongr K σ` is `σ`, viewed over `F`, conjugated by `ι`. -/
@[simp]
theorem coe_restrictScalarsAutCongr_apply (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) = ι.autCongr (σ.restrictScalars F) :=
  (rfl)

/-- `ι.restrictScalarsAutCongr K σ` acts on `Ω'` as `ι ∘ σ ∘ ι⁻¹`. -/
theorem restrictScalarsAutCongr_apply_apply (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) (x : Ω') :
    (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) x = ι (σ (ι.symm x)) :=
  (rfl)

/-- The inverse of `ι.restrictScalarsAutCongr K` acts on `Ω` as `ι⁻¹ ∘ τ ∘ ι`. -/
@[simp]
theorem restrictScalarsAutCongr_symm_apply (ι : Ω ≃ₐ[F] Ω')
    (τ : ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup)
    (x : Ω) : (ι.restrictScalarsAutCongr K).symm τ x = ι.symm ((τ : Gal(Ω'/F)) (ι x)) :=
  (rfl)

/-- Viewed over `F`, the inverse of `ι.restrictScalarsAutCongr K` is conjugation by `ι⁻¹`. -/
@[simp]
theorem restrictScalars_restrictScalarsAutCongr_symm (ι : Ω ≃ₐ[F] Ω')
    (τ : ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup) :
    ((ι.restrictScalarsAutCongr K).symm τ).restrictScalars F = ι.symm.autCongr τ := by
  ext x
  simp

/-- **The models for two isomorphisms are conjugate.** For `ι, ι' : Ω ≃ₐ[F] Ω'`, the model of `σ`
for `ι'` is the conjugate of its model for `ι` by `ι' ∘ ι⁻¹ ∈ Gal(Ω'/F)`. The fields fixed by the
two models correspond in the same way: `(ι' ∘ ι⁻¹)(ι(K)) = ι'(K)`, by `AlgHom.map_fieldRange`. -/
theorem coe_restrictScalarsAutCongr_eq_conj (ι ι' : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    (ι'.restrictScalarsAutCongr K σ : Gal(Ω'/F)) =
      MulAut.conj (ι.symm.trans ι') (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) := by
  ext x
  simp

end AlgEquiv

/-- **For `K = F` the model is all of `Gal(Ω'/F)`.** An `F`-algebra map out of `F` has image the
bottom intermediate field, whose fixing subgroup is everything
(`IntermediateField.fixingSubgroup_bot`). -/
@[simp]
theorem AlgHom.fieldRange_eq_bot {F L : Type*} [Field F] [Field L] [Algebra F L]
    (f : F →ₐ[F] L) : f.fieldRange = ⊥ := by
  ext y
  simp only [AlgHom.mem_fieldRange, IntermediateField.mem_bot, Set.mem_range]
  exact exists_congr fun x ↦ by rw [← f.commutes x, Algebra.algebraMap_self, RingHom.id_apply]

namespace TauCeti

variable {F : Type*} (K : Type*) {Ω Ω' : Type*} [Field F] [Field K] [Field Ω] [Field Ω']
  [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra F Ω']
  [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime]

/-- **The model preserves the cyclotomic character**: the `p`-adic cyclotomic character of
`ι.restrictScalarsAutCongr K σ`, acting on `Ω'`, is that of `σ`, acting on `Ω`. -/
theorem cyclotomicCharacter_restrictScalarsAutCongr (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    cyclotomicCharacter Ω' p (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)).toRingEquiv =
      cyclotomicCharacter Ω p σ.toRingEquiv := by
  rw [AlgEquiv.coe_restrictScalarsAutCongr_apply, cyclotomicCharacter_autCongr,
    AlgEquiv.toRingEquiv_restrictScalars]

end TauCeti
