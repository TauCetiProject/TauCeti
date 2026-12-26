/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist

/-!
# Inner twists on the points of an affine group scheme

Let `G₀` be an affine group scheme over a commutative semiring `R`, with coordinate ring `H`, and
let `S` be a commutative `R`-algebra with an endomorphism `σ` over `R`. For a point `δ : G₀(S)` and
a commutative `R`-algebra `A`, the *inner twist* of `σ` by `δ` is the endomorphism

`x ↦ δ * σ x * δ⁻¹`

of `G₀(A ⊗[R] S)`, where `σ` acts through the factor `S`, and `δ` stands for its image in
`G₀(A ⊗[R] S)`. Its fixed points are the `x` with `δ * σ x = x * δ`. They form the *twisted
centralizer* of `δ`, which is a functor in `A` because the inner twist is natural in `A`.

`H` need not be commutative.

## Main definitions and results

* `AlgHom.innerTwist`: the inner twist of `σ` by `δ`.
* `AlgHom.mem_fixedSubgroup_innerTwist_iff`: its fixed points are the `x` with `δ * σ x = x * δ`.
* `AlgHom.mapValue_map_comp_innerTwist`: functoriality of the inner twist in `A` and `S`.
* `AlgHom.mapValue_twistedNorm`: functoriality of the twisted norm `δ * σ δ * ⋯ * σ^(n - 1) δ`
  (`MonoidHom.twistedNorm`) in `S`.
-/

public section

open AlgHom (mapValue mapValue_mapValue)
open Algebra.TensorProduct TauCeti WithConv
open scoped TensorProduct

/-- **Functoriality of the twisted norm.** If `ψ : S → S'` intertwines the endomorphisms `σ` and
`σ'`, then `G₀(S) → G₀(S')` carries the twisted norm `δ * σ δ * ⋯ * σ^(n - 1) δ` to the twisted norm
of the image of `δ` for `σ'`. -/
theorem AlgHom.mapValue_twistedNorm {R H S S' : Type*} [CommSemiring R] [Semiring H]
    [_root_.Bialgebra R H] [CommSemiring S] [Algebra R S] [CommSemiring S'] [Algebra R S']
    {ψ : S →ₐ[R] S'} {σ : S →ₐ[R] S} {σ' : S' →ₐ[R] S'} (hψ : ψ.comp σ = σ'.comp ψ) (n : ℕ)
    (δ : WithConv (H →ₐ[R] S)) :
    mapValue ψ ((mapValue σ).twistedNorm n δ) = (mapValue σ').twistedNorm n (mapValue ψ δ) := by
  refine MonoidHom.map_twistedNorm _ (fun x ↦ ?_) n δ
  rw [mapValue_mapValue, mapValue_mapValue, hψ]

variable {R H S : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring S]
  [Algebra R S]

/-- The map from the points with values in `S` to those with values in `A ⊗ S`. -/
local notation "incl[" R ", " S ", " A "]" => mapValue (H := H) (includeRight : S →ₐ[R] A ⊗[R] S)

/-- **The inner twist of `σ` by `δ`.** For a point `δ ∈ G₀(S)` this is the endomorphism
`x ↦ δ * σ x * δ⁻¹` of `G₀(A ⊗[R] S)`, where `σ` acts through `id ⊗ σ` and `δ` is regarded as a
point of `G₀(A ⊗[R] S)` through the map `S → A ⊗[R] S`. -/
noncomputable def AlgHom.innerTwist (σ : S →ₐ[R] S) (A : Type*) [CommSemiring A]
    [Algebra R A] (δ : WithConv (H →ₐ[R] S)) :
    WithConv (H →ₐ[R] A ⊗[R] S) →* WithConv (H →ₐ[R] A ⊗[R] S) :=
  (MulAut.conj (incl[R, S, A] δ) : _ →* _).comp (mapValue (map (.id R A) σ))

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- The inner twist is the composite of `σ` with the conjugation by `δ`. -/
theorem AlgHom.innerTwist_def (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S)) :
    σ.innerTwist A δ =
      (MulAut.conj (incl[R, S, A] δ) : _ →* _).comp (mapValue (map (.id R A) σ)) := (rfl)

/-- The inner twist of `σ` by `δ` sends `x` to `δ * σ x * δ⁻¹`. -/
@[simp]
theorem AlgHom.innerTwist_apply (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S))
    (x : WithConv (H →ₐ[R] A ⊗[R] S)) :
    σ.innerTwist A δ x =
      incl[R, S, A] δ * mapValue (map (.id R A) σ) x * (incl[R, S, A] δ)⁻¹ := (rfl)

/-- A point `x` is fixed by the inner twist of `σ` by `δ` if and only if `δ * σ x = x * δ`. -/
theorem AlgHom.mem_fixedSubgroup_innerTwist_iff {σ : S →ₐ[R] S} {δ : WithConv (H →ₐ[R] S)}
    {x : WithConv (H →ₐ[R] A ⊗[R] S)} :
    x ∈ fixedSubgroup (σ.innerTwist A δ) ↔
      incl[R, S, A] δ * mapValue (map (.id R A) σ) x = x * incl[R, S, A] δ :=
  MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul _ _ _

variable {B S' : Type*} [CommSemiring B] [Algebra R B] [CommSemiring S'] [Algebra R S']

/-- **Functoriality of the inner twists.** Let `φ : A → B` be any homomorphism of `R`-algebras and
let `ψ : S → S'` intertwine the endomorphisms `σ` and `σ'`. Then `G₀(A ⊗[R] S) → G₀(B ⊗[R] S')`
intertwines the inner twist of `σ` by `δ` with the inner twist of `σ'` by the image of `δ`. By
`MonoidHom.fixedSubgroupMap` it restricts to the twisted centralizers. -/
theorem AlgHom.mapValue_map_comp_innerTwist (φ : A →ₐ[R] B) {ψ : S →ₐ[R] S'}
    {σ : S →ₐ[R] S} {σ' : S' →ₐ[R] S'} (hψ : ψ.comp σ = σ'.comp ψ) (δ : WithConv (H →ₐ[R] S)) :
    (mapValue (H := H) (map φ ψ)).comp (σ.innerTwist A δ) =
      (σ'.innerTwist B (mapValue ψ δ)).comp (mapValue (map φ ψ)) := by
  have hδ : mapValue (map φ ψ) (incl[R, S, A] δ) = incl[R, S', B] (mapValue ψ δ) := by
    rw [mapValue_mapValue, mapValue_mapValue, map_comp_includeRight]
  rw [AlgHom.innerTwist_def, AlgHom.innerTwist_def, ← hδ]
  refine MonoidHom.comp_conj_comp_of_comp_eq _ ?_ _
  rw [← AlgHom.mapValue_comp, ← AlgHom.mapValue_comp, ← map_comp, ← map_comp, hψ, AlgHom.comp_id,
    AlgHom.id_comp]

/-- **Functoriality of the inner twist in the value algebra.** For every homomorphism `φ : A → B` of
`R`-algebras, `G₀(A ⊗[R] S) → G₀(B ⊗[R] S)` commutes with the inner twists of `σ` by `δ`. -/
theorem AlgHom.mapValue_map_id_comp_innerTwist (φ : A →ₐ[R] B) (σ : S →ₐ[R] S)
    (δ : WithConv (H →ₐ[R] S)) :
    (mapValue (H := H) (map φ (.id R S))).comp (σ.innerTwist A δ) =
      (σ.innerTwist B δ).comp (mapValue (map φ (.id R S))) := by
  simpa only [AlgHom.mapValue_id, MonoidHom.id_apply] using
    AlgHom.mapValue_map_comp_innerTwist φ (ψ := .id R S) (σ := σ) (σ' := σ)
      ((AlgHom.id_comp σ).trans (AlgHom.comp_id σ).symm) δ
