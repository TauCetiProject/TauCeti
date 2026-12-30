/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.LocalField.NormedField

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
  the map by this automorphism.
* `AlgHom.restrictAbsoluteGaloisGroup_toAlgHom`: for algebraic closures, the map is
  `Field.absoluteGaloisGroup.mapOfAlgebra`.
* `AlgHom.injective_restrictAbsoluteGaloisGroup_of_denseRange`,
  `TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra_of_denseRange`: the absolute Galois group of a
  nonarchimedean local field embeds into that of a dense subfield, such as a global field in its
  completion.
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

/-- For the embedding of algebraic closures given by an algebra structure,
`AlgHom.restrictAbsoluteGaloisGroup` is Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra`. -/
theorem AlgHom.restrictAbsoluteGaloisGroup_toAlgHom
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (τ : Field.absoluteGaloisGroup F) :
    (IsScalarTower.toAlgHom K (AlgebraicClosure K)
      (AlgebraicClosure F)).restrictAbsoluteGaloisGroup τ =
      Field.absoluteGaloisGroup.mapOfAlgebra K F τ :=
  (AlgHom.restrictAbsoluteGaloisGroup_eq_iff _).2 fun x ↦
    TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K F τ x

section DenseSubfield

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open TauCeti in
/-- **The absolute Galois group of a local field embeds into that of a dense subfield.** Let `K` be
a dense subfield of a nonarchimedean local field `F`, and `j` an embedding over `K` of a separably
closed normal extension `E` of `K` into an algebraic closure of `F`. Restriction along `j` is an
injective homomorphism `G_F → Gal(E/K)`. -/
theorem AlgHom.injective_restrictAbsoluteGaloisGroup_of_denseRange [IsSepClosed E]
    (j : E →ₐ[K] AlgebraicClosure F) (hK : DenseRange (algebraMap K F)) :
    Function.Injective j.restrictAbsoluteGaloisGroup := by
  -- The normalized absolute value of `F` induces the given topology.
  let := normalizedNormedField F
  have := normalizedNormedField_isUltrametricDist F
  have := normalizedNormedField_completeSpace F
  have hK' : @DenseRange F (normalizedNormedFieldTopology F) K (algebraMap K F) := by
    rwa [normalizedNormedField_topology_eq]
  intro σ τ h
  rw [j.restrictAbsoluteGaloisGroup_apply, j.restrictAbsoluteGaloisGroup_apply] at h
  exact j.injective_restrictNormalHom_comp_restrictScalarsHom_of_denseRange (L := F) hK' h

/-- Mathlib's homomorphism `Field.absoluteGaloisGroup.mapOfAlgebra K F : G_F → G_K` is injective for
a dense subfield `K` of a nonarchimedean local field `F`. -/
theorem TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra_of_denseRange
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (hK : DenseRange (algebraMap K F)) :
    Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra K F) := fun σ τ h ↦
  (IsScalarTower.toAlgHom K (AlgebraicClosure K)
    (AlgebraicClosure F)).injective_restrictAbsoluteGaloisGroup_of_denseRange hK <| by
      rwa [AlgHom.restrictAbsoluteGaloisGroup_toAlgHom, AlgHom.restrictAbsoluteGaloisGroup_toAlgHom]

end DenseSubfield
