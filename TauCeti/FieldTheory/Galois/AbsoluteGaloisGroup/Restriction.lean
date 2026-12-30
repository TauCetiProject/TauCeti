/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.KrullTopology

/-!
# Restricting the absolute Galois group along an embedding of a normal extension

Let `F/K` be a field extension, not necessarily algebraic, `E/K` a normal extension and
`j : E →ₐ[K] Fᵃˡᵍ` an embedding over `K` into an algebraic closure of `F`. An element `τ` of
`G_F = Gal(Fᵃˡᵍ/F)` preserves the image of `j`, and so induces an automorphism of `E` over `K`. This
gives a continuous homomorphism

```text
j.restrictAbsoluteGaloisGroup : G_F →ₜ* Gal(E/K),   j (j.restrictAbsoluteGaloisGroup τ x) = τ (j x).
```

For `K` a global field and `F` its completion at a place `v`, the embedding `j` is a choice of a
place of `E` above `v`, and the image is its decomposition group. For `E` an algebraic closure of
`K`, this is Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra`, with the embedding as an explicit
argument, so that two embeddings can be compared.

## Main definitions

* `AlgHom.restrictAbsoluteGaloisGroup j`: the continuous homomorphism `G_F →ₜ* Gal(E/K)`.

## Main results

* `AlgHom.restrictAbsoluteGaloisGroup_commutes`, `AlgHom.restrictAbsoluteGaloisGroup_eq_iff`: the
  automorphism of `E` induced by `τ` is the one that `j` intertwines with `τ`.
* `AlgHom.restrictAbsoluteGaloisGroup_comp`: precomposing `j` with an automorphism of `E` conjugates
  the map by this automorphism. Every other embedding is of this form
  (`AlgHom.existsUnique_comp_eq_of_normal`).
* `AlgHom.restrictNormalHom_restrictAbsoluteGaloisGroup`,
  `AlgHom.restrictAbsoluteGaloisGroup_restrictScalars_comp`: compatibility with restriction to a
  smaller normal extension of `K`, and with a further extension of `F`.
* `AlgHom.isOpen_ker_restrictAbsoluteGaloisGroup`: for `E/K` finite, the kernel is open.
* `AlgHom.restrictAbsoluteGaloisGroup_toAlgHom`: for algebraic closures, the map is
  `Field.absoluteGaloisGroup.mapOfAlgebra`.
* `AlgHom.absoluteGaloisGroupRestrictEquiv_restrictAbsoluteGaloisGroup`: for algebraic closures, the
  map is `TauCeti.absoluteGaloisGroupMap` on the separable closures.
-/

public section

noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E] [Normal K E]

/-- **Restriction of the absolute Galois group of `F` along an embedding** `j : E →ₐ[K] Fᵃˡᵍ` of a
normal extension `E/K`, for an extension `F/K`. The source is Mathlib's
`Field.absoluteGaloisGroup F`. That type carries its own group instance, which is not reducibly the
one of `Gal(Fᵃˡᵍ/F)`, so the characterizing equations of `AlgHom.restrictNormalHom` are restated
below for this source. -/
def AlgHom.restrictAbsoluteGaloisGroup (j : E →ₐ[K] AlgebraicClosure F) :
    Field.absoluteGaloisGroup F →ₜ* Gal(E/K) where
  toMonoidHom := j.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)
  continuous_toFun := j.continuous_restrictNormalHom.comp
    (AlgEquiv.continuous_restrictScalarsHom K F (AlgebraicClosure F))

/-- `j.restrictAbsoluteGaloisGroup τ` is the restriction along `j` of `τ`, regarded as an
automorphism over `K`. -/
theorem AlgHom.restrictAbsoluteGaloisGroup_apply (j : E →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) :
    j.restrictAbsoluteGaloisGroup τ = j.restrictNormalHom (AlgEquiv.restrictScalarsHom K τ) :=
  (rfl)

/-- `j.restrictAbsoluteGaloisGroup τ` is the automorphism of `E` intertwined with `τ` by `j`. -/
@[simp]
theorem AlgHom.restrictAbsoluteGaloisGroup_commutes (j : E →ₐ[K] AlgebraicClosure F)
    (τ : Field.absoluteGaloisGroup F) (x : E) :
    j (j.restrictAbsoluteGaloisGroup τ x) = τ.toRingEquiv (j x) :=
  j.restrictNormalHom_commutes _ x

/-- `j.restrictAbsoluteGaloisGroup τ` is the unique automorphism of `E` intertwined with `τ` by
`j`. -/
theorem AlgHom.restrictAbsoluteGaloisGroup_eq_iff (j : E →ₐ[K] AlgebraicClosure F)
    {τ : Field.absoluteGaloisGroup F} {σ : Gal(E/K)} :
    j.restrictAbsoluteGaloisGroup τ = σ ↔ ∀ x, j (σ x) = τ.toRingEquiv (j x) :=
  ⟨fun h x ↦ h ▸ j.restrictAbsoluteGaloisGroup_commutes τ x, fun h ↦ AlgEquiv.ext fun x ↦
    j.injective ((j.restrictAbsoluteGaloisGroup_commutes τ x).trans (h x).symm)⟩

/-- Precomposing `j` with an automorphism `ρ` of `E/K` conjugates `j.restrictAbsoluteGaloisGroup` by
`ρ`. -/
theorem AlgHom.restrictAbsoluteGaloisGroup_comp (j : E →ₐ[K] AlgebraicClosure F) (ρ : Gal(E/K))
    (τ : Field.absoluteGaloisGroup F) :
    (j.comp (ρ : E →ₐ[K] E)).restrictAbsoluteGaloisGroup τ =
      ρ⁻¹ * j.restrictAbsoluteGaloisGroup τ * ρ :=
  j.restrictNormalHom_comp ρ _

/-- Restriction along `j` followed by restriction along an embedding `f : M →ₐ[K] E` of a normal
extension `M/K` is restriction along `j ∘ f`. -/
@[simp]
theorem AlgHom.restrictNormalHom_restrictAbsoluteGaloisGroup {M : Type*} [Field M] [Algebra K M]
    [Normal K M] (j : E →ₐ[K] AlgebraicClosure F) (f : M →ₐ[K] E)
    (τ : Field.absoluteGaloisGroup F) :
    f.restrictNormalHom (j.restrictAbsoluteGaloisGroup τ) =
      (j.comp f).restrictAbsoluteGaloisGroup τ := by
  simp only [AlgHom.restrictAbsoluteGaloisGroup_apply, AlgHom.restrictNormalHom_restrictNormalHom]

open Field.absoluteGaloisGroup in
/-- For an extension `N/F` and an embedding `f : Fᵃˡᵍ →ₐ[F] Nᵃˡᵍ`, restriction along `f ∘ j` is
restriction along `f` followed by restriction along `j`. -/
theorem AlgHom.restrictAbsoluteGaloisGroup_restrictScalars_comp {N : Type*} [Field N] [Algebra F N]
    [Algebra K N] [IsScalarTower K F N] (j : E →ₐ[K] AlgebraicClosure F)
    (f : AlgebraicClosure F →ₐ[F] AlgebraicClosure N) (τ : Field.absoluteGaloisGroup N) :
    ((f.restrictScalars K).comp j).restrictAbsoluteGaloisGroup τ =
      j.restrictAbsoluteGaloisGroup (toAlgEquiv.symm (f.restrictAbsoluteGaloisGroup τ)) := by
  rw [AlgHom.restrictAbsoluteGaloisGroup_eq_iff]
  intro x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, j.restrictAbsoluteGaloisGroup_commutes]
  -- `toAlgEquiv` is the identity, between two definitionally equal types.
  exact f.restrictAbsoluteGaloisGroup_commutes τ (j x)

/-- For a finite normal extension `E/K`, restriction along `j` has open kernel. -/
theorem AlgHom.isOpen_ker_restrictAbsoluteGaloisGroup [FiniteDimensional K E]
    (j : E →ₐ[K] AlgebraicClosure F) :
    IsOpen ((j.restrictAbsoluteGaloisGroup : Field.absoluteGaloisGroup F →* Gal(E/K)).ker :
      Set (Field.absoluteGaloisGroup F)) := by
  rw [MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage j.restrictAbsoluteGaloisGroup.continuous

/-- For the embedding of algebraic closures given by an algebra structure,
`AlgHom.restrictAbsoluteGaloisGroup` is Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra`. -/
@[simp]
theorem AlgHom.restrictAbsoluteGaloisGroup_toAlgHom
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (τ : Field.absoluteGaloisGroup F) :
    (IsScalarTower.toAlgHom K (AlgebraicClosure K)
      (AlgebraicClosure F)).restrictAbsoluteGaloisGroup τ =
      Field.absoluteGaloisGroup.mapOfAlgebra K F τ :=
  (AlgHom.restrictAbsoluteGaloisGroup_eq_iff _).2 fun x ↦
    TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K F τ x

/-- For an embedding `j` of algebraic closures, restriction along `j` corresponds to restriction
along the embedding of separable closures given by `j`. -/
theorem AlgHom.absoluteGaloisGroupRestrictEquiv_restrictAbsoluteGaloisGroup
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) (τ : Field.absoluteGaloisGroup F) :
    TauCeti.absoluteGaloisGroupRestrictEquiv K (j.restrictAbsoluteGaloisGroup τ) =
      TauCeti.absoluteGaloisGroupMap j.restrictSeparableClosure
        (TauCeti.absoluteGaloisGroupRestrictEquiv F τ) :=
  ((TauCeti.absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff j).2 fun x ↦
    (j.restrictAbsoluteGaloisGroup_commutes τ x).symm).symm
