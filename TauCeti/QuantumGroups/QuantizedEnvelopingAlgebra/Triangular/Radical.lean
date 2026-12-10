/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Radical

import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Quotient

/-!
# Triangular decomposition of the radical presentation

Multiplication identifies Lusztig's radical presentation with the tensor product of its
negative half, the group algebra of the full toral lattice, and its positive half.
The two halves are copies of Lusztig's half algebra, and the toral elements are linearly
independent.

The proof applies the triangular quotient construction to the pairing radical, following
Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
algebras of diagonal type*, Proposition 4.17, with the full toral group algebra.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra.RadicalQuotient

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ" => cartanBraiding D q
local notation "H" => Half χ (cartanBraiding_symm D q)
local notation "U" => RadicalQuotient D q
local notation "J" => halfIdeal χ (cartanBraiding_symm D q)
local notation "T" => AddMonoidAlgebra K Y

private theorem ker_ofWithoutSerre_eq_span :
    TwoSidedIdeal.ker (ofWithoutSerre D q) =
      TwoSidedIdeal.span (WithoutSerre.negativeAlgHom D q '' J ∪
        WithoutSerre.positiveAlgHom D q '' J) := by
  rw [ker_ofWithoutSerre, PresentationRelation.relationsIdeal_def]
  have hJ : (J : Set (FreeAlgebra K ι)) = halfRadical χ :=
    Set.ext fun _ => mem_halfIdeal χ (cartanBraiding_symm D q)
  rw [hJ]

/-- Multiply an element of Lusztig's negative half, a toral element, and an element of the
positive half in the radical presentation. -/
def triangularMap : H ⊗[K] (T ⊗[K] H) →ₗ[K] U :=
  WithoutSerre.triangularQuotientMap (ofWithoutSerre D q) (ker_ofWithoutSerre_eq_span D q).ge

/-- On a pure tensor the triangular map multiplies the three canonical images. -/
@[simp]
theorem triangularMap_tmul (x : H) (a : T) (z : H) :
    triangularMap D q (x ⊗ₜ (a ⊗ₜ z)) =
      negativeHalf D q x * (torusAlgHom D q a * positiveHalf D q z) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ (cartanBraiding_symm D q) x
  obtain ⟨z, rfl⟩ := halfMk_surjective χ (cartanBraiding_symm D q) z
  rw [negativeHalf_halfMk, positiveHalf_halfMk, torusAlgHom_apply]
  simp only [triangularMap, halfMk_def,
    Ideal.Quotient.mkₐ_eq_mk, WithoutSerre.triangularQuotientMap_tmul_mk,
    WithoutSerre.triangularMap_tmul, map_mul]

variable {D q}

/-- Multiplication identifies the radical presentation with
`f ⊗ K[Y] ⊗ f` for every nonzero parameter. -/
def triangularEquiv (hq : q ≠ 0) : H ⊗[K] (T ⊗[K] H) ≃ₗ[K] U :=
  WithoutSerre.triangularQuotientEquiv hq WithoutSerre.isTorusSkewStable_halfIdeal
    WithoutSerre.isTorusSkewStable_halfIdeal (ofWithoutSerre_surjective D q)
    (ker_ofWithoutSerre_eq_span D q)

/-- The forward map of the triangular equivalence is multiplication. -/
@[simp]
theorem triangularEquiv_apply (hq : q ≠ 0) (v : H ⊗[K] (T ⊗[K] H)) :
    triangularEquiv hq v = triangularMap D q v := by
  simp only [triangularEquiv, WithoutSerre.coe_triangularQuotientEquiv, triangularMap]

/-- The triangular multiplication map in the radical presentation is bijective. -/
theorem triangularMap_bijective (hq : q ≠ 0) : Function.Bijective (triangularMap D q) := by
  rw [← funext (triangularEquiv_apply (D := D) hq)]
  exact (triangularEquiv hq).bijective

private theorem half_one_ne_zero : (1 : H) ≠ 0 := fun h =>
  (one_ne_zero : (1 : K) ≠ 0) (by
    simpa using congrArg (halfAugmentation χ (cartanBraiding_symm D q)) h)

/-- The negative copy of Lusztig's half embeds in the radical presentation. -/
theorem negativeHalf_injective (hq : q ≠ 0) : Function.Injective (negativeHalf D q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hn
  exact tmul_ne_zero hn (tmul_ne_zero (one_ne_zero : (1 : T) ≠ 0) half_one_ne_zero)
    ((injective_iff_map_eq_zero _).1 (triangularMap_bijective hq).1 _ (by simp [hx]))

/-- The positive copy of Lusztig's half embeds in the radical presentation. -/
theorem positiveHalf_injective (hq : q ≠ 0) : Function.Injective (positiveHalf D q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hn
  exact tmul_ne_zero half_one_ne_zero (tmul_ne_zero (one_ne_zero : (1 : T) ≠ 0) hn)
    ((injective_iff_map_eq_zero _).1 (triangularMap_bijective hq).1 _ (by simp [hx]))

/-- The group algebra of the full torus embeds in the radical presentation. -/
theorem torusAlgHom_injective (hq : q ≠ 0) : Function.Injective (torusAlgHom D q) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hn
  exact tmul_ne_zero half_one_ne_zero (tmul_ne_zero hn half_one_ne_zero)
    ((injective_iff_map_eq_zero _).1 (triangularMap_bijective (D := D) hq).1 _ (by simp [ha]))

/-- The toral generators indexed by the full lattice are linearly independent. -/
theorem linearIndependent_k (hq : q ≠ 0) : LinearIndependent K (k D q) := by
  simpa [Function.comp_def, AddMonoidAlgebra.basis_apply] using
    (AddMonoidAlgebra.basis Y K).linearIndependent.map' (torusAlgHom D q).toLinearMap
      (LinearMap.ker_eq_bot.mpr (torusAlgHom_injective hq))

variable (D q)

/-- The image of the negative half is the subalgebra generated by the negative generators. -/
theorem range_negativeHalf : (negativeHalf D q).range = Algebra.adjoin K (Set.range (f D q)) := by
  rw [← Algebra.map_top, ← adjoin_range_halfGenerator χ (cartanBraiding_symm D q),
    AlgHom.map_adjoin, ← Set.range_comp]
  simp [Function.comp_def]

/-- The image of the positive half is the subalgebra generated by the positive generators. -/
theorem range_positiveHalf : (positiveHalf D q).range = Algebra.adjoin K (Set.range (e D q)) := by
  rw [← Algebra.map_top, ← adjoin_range_halfGenerator χ (cartanBraiding_symm D q),
    AlgHom.map_adjoin, ← Set.range_comp]
  simp [Function.comp_def]

/-- The image of the toral group algebra is the subalgebra generated by the toral generators. -/
theorem range_torusAlgHom : (torusAlgHom D q).range = Algebra.adjoin K (Set.range (k D q)) := by
  have hspan := Algebra.span_le_adjoin K (Set.range (AddMonoidAlgebra.basis Y K))
  rw [(AddMonoidAlgebra.basis Y K).span_eq] at hspan
  have hadjoin : Algebra.adjoin K (Set.range (AddMonoidAlgebra.basis Y K)) = ⊤ :=
    top_le_iff.mp fun _ _ => hspan Submodule.mem_top
  rw [← Algebra.map_top, ← hadjoin, AlgHom.map_adjoin, ← Set.range_comp]
  simp [Function.comp_def, AddMonoidAlgebra.basis_apply]

variable {D q}

/-- Lusztig's half is isomorphic to the subalgebra generated by the negative generators. -/
def negativePartEquiv (hq : q ≠ 0) : H ≃ₐ[K] Algebra.adjoin K (Set.range (f D q)) :=
  (AlgEquiv.ofInjective _ (negativeHalf_injective hq)).trans
    (Subalgebra.equivOfEq _ _ (range_negativeHalf D q))

/-- Lusztig's half is isomorphic to the subalgebra generated by the positive generators. -/
def positivePartEquiv (hq : q ≠ 0) : H ≃ₐ[K] Algebra.adjoin K (Set.range (e D q)) :=
  (AlgEquiv.ofInjective _ (positiveHalf_injective hq)).trans
    (Subalgebra.equivOfEq _ _ (range_positiveHalf D q))

/-- The full toral group algebra is isomorphic to the subalgebra generated by the toral
generators. -/
def torusPartEquiv (hq : q ≠ 0) : T ≃ₐ[K] Algebra.adjoin K (Set.range (k D q)) :=
  (AlgEquiv.ofInjective _ (torusAlgHom_injective hq)).trans
    (Subalgebra.equivOfEq _ _ (range_torusAlgHom D q))

@[simp]
theorem coe_negativePartEquiv_apply (hq : q ≠ 0) (x : H) :
    (negativePartEquiv hq x : U) = negativeHalf D q x := (rfl)

@[simp]
theorem coe_positivePartEquiv_apply (hq : q ≠ 0) (z : H) :
    (positivePartEquiv hq z : U) = positiveHalf D q z := (rfl)

@[simp]
theorem coe_torusPartEquiv_apply (hq : q ≠ 0) (a : T) :
    (torusPartEquiv (D := D) hq a : U) = torusAlgHom D q a := (rfl)

local notation "U⁻" => Algebra.adjoin K (Set.range (f D q))
local notation "U⁰" => Algebra.adjoin K (Set.range (k D q))
local notation "U⁺" => Algebra.adjoin K (Set.range (e D q))

/-- Multiplication is a linear equivalence from the tensor product of the three subalgebras
generated by the negative, toral and positive generators to the radical presentation. -/
def triangularPartsEquiv (hq : q ≠ 0) : U⁻ ⊗[K] (U⁰ ⊗[K] U⁺) ≃ₗ[K] U :=
  (TensorProduct.congr (negativePartEquiv hq).symm.toLinearEquiv
    (TensorProduct.congr (torusPartEquiv (D := D) hq).symm.toLinearEquiv
      (positivePartEquiv hq).symm.toLinearEquiv)).trans (triangularEquiv hq)

@[simp]
theorem triangularPartsEquiv_tmul (hq : q ≠ 0) (x : U⁻) (a : U⁰) (z : U⁺) :
    triangularPartsEquiv hq (x ⊗ₜ (a ⊗ₜ z)) = (x : U) * ((a : U) * (z : U)) := by
  obtain ⟨x, rfl⟩ := (negativePartEquiv hq).surjective x
  obtain ⟨a, rfl⟩ := (torusPartEquiv (D := D) hq).surjective a
  obtain ⟨z, rfl⟩ := (positivePartEquiv hq).surjective z
  simp [triangularPartsEquiv]

end TauCeti.QuantizedEnvelopingAlgebra.RadicalQuotient
