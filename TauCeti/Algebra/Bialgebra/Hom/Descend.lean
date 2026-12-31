/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Descent of bialgebras and their homomorphisms

`AlgHom.bialgebraOfSurjective` descends a bialgebra structure along a surjective algebra map
when the coproduct and counit factor through it. `AlgHom.toBialgHomOfSurjective` bundles the
surjection as a bialgebra map.

If an algebra homomorphism becomes a bialgebra homomorphism after precomposition with a
surjective bialgebra homomorphism, it preserves both the counit and the comultiplication.
This gives two ways to descend a bialgebra homomorphism `φ` through a surjection `g`.

* `BialgHom.ofCompOfSurjective` uses a specified factorization of the underlying algebra map.
  This allows quotient constructions to retain their usual evaluation rules.
* `BialgHom.descend` only needs `φ` to be constant on the fibres of `g`.
-/

public section

namespace AlgHom

open Bialgebra Coalgebra
open scoped TensorProduct

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Algebra R B] (q : A →ₐ[R] B) (hq : Function.Surjective q)
  (δ : B →ₐ[R] B ⊗[R] B) (ε : B →ₐ[R] R)
  (hδ : δ.comp q = (Algebra.TensorProduct.map q q).comp (comulAlgHom R A))
  (hε : ε.comp q = counitAlgHom R A)

/-- A surjective algebra map transports the bialgebra axioms to compatible operations.

The descent of the coalgebra axioms adapts Robert Hawkins' proof for ideal quotients in
[Mathlib.RingTheory.Bialgebra.Quotient](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/RingTheory/Bialgebra/Quotient.lean)
to general surjective algebra maps. -/
noncomputable abbrev bialgebraOfSurjective : Bialgebra R B := by
  have hδlin : δ.toLinearMap ∘ₗ q.toLinearMap =
      TensorProduct.map q.toLinearMap q.toLinearMap ∘ₗ comul := by
    rw [← AlgHom.comp_toLinearMap, hδ]
    simp only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq, toLinearMap_comulAlgHom]
  have hεlin : ε.toLinearMap ∘ₗ q.toLinearMap = counit := by
    rw [← AlgHom.comp_toLinearMap, hε, toLinearMap_counitAlgHom]
  refine .ofAlgHom δ ε ?_ ?_ ?_ <;>
    refine (AlgHom.cancel_right hq).mp (AlgHom.toLinearMap_injective ?_) <;>
    simp only [coassoc_simps, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      hδlin, hεlin]
  · simp [coassoc_simps]
  · rw [CoassocSimps.map_counit_comp_comul_left]
    ext x
    simp
  · rw [CoassocSimps.map_counit_comp_comul_right]
    ext x
    simp

/-- The descended coproduct is the given algebra map. -/
@[simp] theorem bialgebraOfSurjective_comulAlgHom :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    comulAlgHom R B = δ := (rfl)

/-- The descended counit is the given algebra map. -/
@[simp] theorem bialgebraOfSurjective_counitAlgHom :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    counitAlgHom R B = ε := (rfl)

@[simp] theorem bialgebraOfSurjective_comul :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    comul (R := R) = δ.toLinearMap := (rfl)

@[simp] theorem bialgebraOfSurjective_counit :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    counit (R := R) = ε.toLinearMap := (rfl)

/-- The original surjection as a morphism to the descended bialgebra. -/
noncomputable def toBialgHomOfSurjective :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    A →ₐc[R] B :=
  letI := bialgebraOfSurjective q hq δ ε hδ hε
  BialgHom.ofAlgHom q hε hδ.symm

@[simp] theorem toBialgHomOfSurjective_toAlgHom :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    (toBialgHomOfSurjective q hq δ ε hδ hε).toAlgHom = q := (rfl)

@[simp] theorem toBialgHomOfSurjective_apply (x : A) :
    letI := bialgebraOfSurjective q hq δ ε hδ hε
    toBialgHomOfSurjective q hq δ ε hδ hε x = q x := (rfl)

end AlgHom

namespace BialgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Bialgebra R A] [Bialgebra R B] [Bialgebra R C]
  (g : A →ₐc[R] B) (hg : Function.Surjective g) (φ : A →ₐc[R] C)

/-- Promote an algebra map `q` to a bialgebra map when its composite with a surjective
bialgebra map `g` is the underlying algebra map of `φ`. -/
def ofCompOfSurjective (q : B →ₐ[R] C) (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    B →ₐc[R] C :=
  .ofAlgHom q
    (by
      apply (AlgHom.cancel_right (f := g.toAlgHom) hg).mp
      rw [AlgHom.comp_assoc, hq]
      exact φ.counitAlgHom_comp.trans g.counitAlgHom_comp.symm)
    (by
      apply (AlgHom.cancel_right (f := g.toAlgHom) hg).mp
      rw [AlgHom.comp_assoc, ← g.map_comp_comulAlgHom, ← AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, hq, φ.map_comp_comulAlgHom,
        AlgHom.comp_assoc, hq])

@[simp] theorem ofCompOfSurjective_apply (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) (b : B) :
    g.ofCompOfSurjective hg φ q hq b = q b := by
  rw [ofCompOfSurjective, ofAlgHom_apply]

@[simp] theorem ofCompOfSurjective_toAlgHom (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    (g.ofCompOfSurjective hg φ q hq).toAlgHom = q :=
  AlgHom.ext (g.ofCompOfSurjective_apply hg φ q hq)

/-- The promoted bialgebra map recovers the given map after precomposition. -/
@[simp] theorem ofCompOfSurjective_comp (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    (g.ofCompOfSurjective hg φ q hq).comp g = φ := by
  apply coe_toAlgHom_injective
  rw [comp_toAlgHom, ofCompOfSurjective_toAlgHom, hq]

variable (h : ∀ a b, g a = g b → φ a = φ b)

/-- Descend a bialgebra homomorphism constant on the fibres of a surjective one. -/
noncomputable def descend : B →ₐc[R] C :=
  g.ofCompOfSurjective hg φ (g.toAlgHom.descend hg φ.toAlgHom h)
    (g.toAlgHom.descend_comp hg φ.toAlgHom h)

@[simp] theorem descend_toAlgHom :
    (g.descend hg φ h).toAlgHom = g.toAlgHom.descend hg φ.toAlgHom h := by
  rw [descend, ofCompOfSurjective_toAlgHom]

@[simp] theorem descend_comp : (g.descend hg φ h).comp g = φ := by
  rw [descend, ofCompOfSurjective_comp]

@[simp] theorem descend_apply (a : A) : g.descend hg φ h (g a) = φ a := by
  rw [← comp_apply, descend_comp]

/-- Precomposition by the surjection determines the descended bialgebra map uniquely. -/
theorem descend_unique (ψ : B →ₐc[R] C) (hψ : ψ.comp g = φ) :
    ψ = g.descend hg φ h := by
  apply BialgHom.coe_toAlgHom_injective
  rw [descend_toAlgHom]
  apply g.toAlgHom.descend_unique hg φ.toAlgHom h
  rw [← comp_toAlgHom, hψ]

end BialgHom
