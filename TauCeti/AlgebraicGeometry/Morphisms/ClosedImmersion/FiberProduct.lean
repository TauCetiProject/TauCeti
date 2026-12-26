/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Category.Ring.Pushout

/-!
# Closed immersions into fibre products of affine schemes

A morphism `k : R ⟶ X ×_S Y` into a fibre product of affine schemes is a closed immersion exactly
when `R` is affine and the ring homomorphism `Γ(X) ⊗[ℤ] Γ(Y) →+* Γ(R)` given by the two components
of `k` is surjective (`AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap`).
The base `S` does not enter, because `Γ(X) ⊗[ℤ] Γ(Y)` surjects onto `Γ(X ×_S Y)`. For `R` a fibre
product of `X` and `Y` over a scheme or an algebraic space over `S`, this is the test of
separatedness on affine charts.

## Main results

* `AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap`: the criterion.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

/-- A morphism `k : R ⟶ P` to a fibre product `P = X ×_S Y` of affine schemes is a closed immersion
exactly when `R` is affine and the ring homomorphism `Γ(X) ⊗[ℤ] Γ(Y) →+* Γ(R)` given by the
components `p` and `q` of `k` is surjective. -/
theorem AlgebraicGeometry.isClosedImmersion_iff_isAffine_and_surjective_productMap
    {R P X Y S : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine S] {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) {k : R ⟶ P} {p : R ⟶ X} {q : R ⟶ Y}
    (hp : k ≫ fst = p) (hq : k ≫ snd = q) :
    IsClosedImmersion k ↔ IsAffine R ∧ Function.Surjective
      (Algebra.TensorProduct.productMap p.appTop.hom.toIntAlgHom q.appTop.hom.toIntAlgHom) := by
  have : IsAffine P := .of_isPullback h
  have hk : Algebra.TensorProduct.productMap p.appTop.hom.toIntAlgHom q.appTop.hom.toIntAlgHom =
      k.appTop.hom.toIntAlgHom.comp (Algebra.TensorProduct.productMap
        fst.appTop.hom.toIntAlgHom snd.appTop.hom.toIntAlgHom) := by
    rw [← hp, ← hq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    ext <;> simp
  rw [hk, AlgHom.coe_comp, (CommRingCat.surjective_productMap_of_isPushout
    (isPushout_appTop_of_isPullback h)).of_comp_iff]
  exact ⟨fun _ ↦ IsClosedImmersion.isAffine_surjective_of_isAffine k,
    fun ⟨_, hs⟩ ↦ .of_surjective_of_isAffine k hs⟩
