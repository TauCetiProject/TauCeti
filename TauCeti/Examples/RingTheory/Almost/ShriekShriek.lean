/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Almost.ShriekShriek

/-!
# Examples of the unitisation `B_!!`

These examples test the unitisation `R_!! = (V ⊕ m~ ⊗[V] R) ⧸ I` of
`TauCeti.Almost.BasicSetup.ShriekShriek` and the functor `B ↦ B_!!` of
`TauCeti.Almost.Algebra.shriekShriek`:

* in the classical setup `(ℤ, ℤ)`, adding the relations of `2 ⊗ 3` and `5 ⊗ 7` gives the element
  `(41, -(2 ⊗ 3 + 5 ⊗ 7) ⊗ 1)` of `ℤ ⊕ ℤ_!`;
* for every setup, `V_!! → V` is bijective, and so is `((V^a)_*)_!! → V`: the unitisation of the
  almost algebra `V^a` is `V`;
* in the classical setup, `R_!! → R` is bijective for every `R`, and so is `B_!! → B_*` for every
  almost algebra `B`;
* in the zero setup, `R_! = 0` and `V → R_!!` is bijective for every `R`;
* the classical, zero-setup and unit-algebra cases are exact, and so is every almost algebra in
  the classical setup.

The adjunction counit is invertible at the unit algebra and at all classical algebras.
In the zero setup it need not be invertible, as the product algebra `ℤ × ℤ` shows.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2.
-/

open CategoryTheory TensorProduct TauCeti.Almost TauCeti.Almost.BasicSetup

variable {V : Type*} [CommRing V]

/-! ### The relations in a classical setup -/

-- In the classical setup `(ℤ, ℤ)`, the relations for `2 ⊗ 3` and `5 ⊗ 7` add up to
-- `(41, -(2 ⊗ 3 + 5 ⊗ 7) ⊗ 1)`.
example :
    let x : (classical ℤ).ideal := ⟨2, by simp [classical_ideal]⟩
    let y : (classical ℤ).ideal := ⟨3, by simp [classical_ideal]⟩
    let z : (classical ℤ).ideal := ⟨5, by simp [classical_ideal]⟩
    let w : (classical ℤ).ideal := ⟨7, by simp [classical_ideal]⟩
    (classical ℤ).shriekShriekRel ℤ (x ⊗ₜ y) + (classical ℤ).shriekShriekRel ℤ (z ⊗ₜ w) =
      Unitization.inl 41 -
        (Shriek.equiv (classical ℤ) ℤ ((x ⊗ₜ y + z ⊗ₜ w) ⊗ₜ 1) :
          Unitization ℤ ((classical ℤ).Shriek ℤ)) := by
  intro x y z w
  rw [← map_add, shriekShriekRel_apply, map_add, tildeMul_tmul, tildeMul_tmul]
  norm_num [x, y, z, w]

/-! ### The unit algebra -/

-- For every setup, `V_!! → V` is bijective.
example (S : BasicSetup V) : Function.Bijective (S.shriekShriekCounit V) :=
  S.shriekShriekCounit_self_bijective

-- At the unit algebra, the counit gives the isomorphism from the unitisation to `V`.
example {V : Type} [CommRing V] (S : BasicSetup V) :
    IsIso ((Algebra.shriekShriekAdj S).counit.app (CommAlgCat.of V V)) :=
  (Algebra.isIso_shriekShriekAdj_counit_app_iff S _).mpr S.shriekShriekCounit_self_bijective

-- `V` is exact for every setup: `t ↦ t ⊗ 1` is injective on `m~`.
example (S : BasicSetup V) : S.IsShriekShriekExact V :=
  S.isShriekShriekExact_of_lTensor_injective V <| by
    rw [Algebra.linearMap_self, LinearMap.lTensor_id]
    exact Function.injective_id

/-! ### The classical setup -/

-- In the classical setup, `R_!! → R` is bijective.
example (R : Type*) [CommRing R] [Algebra V R] :
    Function.Bijective ((classical V).shriekShriekCounit R) :=
  isAlmostIso_classical_iff.mp ((classical V).isAlmostIso_shriekShriekCounit R)

-- Over a classical setup, the counit is an isomorphism even away from the unit algebra.
example {V : Type} [CommRing V] (R : CommAlgCat V) :
    IsIso ((Algebra.shriekShriekAdj (classical V)).counit.app R) := by infer_instance

-- In the classical setup, `B_!! → B_*` is an isomorphism for every almost algebra `B`.
example {V : Type} [CommRing V] (B : Algebra (classical V)) :
    IsIso ((Algebra.shriekShriekToElements (classical V)).app B) := by
  rw [Algebra.shriekShriekToElements_app, shriekShriekToId_app,
    ConcreteCategory.isIso_iff_bijective, ConcreteCategory.hom_ofHom]
  exact isAlmostIso_classical_iff.mp ((classical V).isAlmostIso_shriekShriekCounit _)

-- In the classical setup every algebra is exact, since `m~ → m = V` is injective.
example (R : Type*) [CommRing R] [Algebra V R] : (classical V).IsShriekShriekExact R :=
  (classical V).isShriekShriekExact_of_tildeMul_injective R classical_tildeMul_bijective.1

-- In the classical setup every almost algebra is exact.
example {V : Type} [CommRing V] (B : Algebra (classical V)) : B.IsExact :=
  Algebra.isExact_of_tildeMul_injective _ classical_tildeMul_bijective.1 B

/-! ### The zero setup -/

-- In the zero setup, `m~ = 0`, so every algebra is exact.
example (R : Type*) [CommRing R] [Algebra V R] : (zero V).IsShriekShriekExact R :=
  (zero V).isShriekShriekExact_of_tildeMul_injective R <| by
    rw [zero_tildeMul]
    exact fun s t _ ↦ (zero_tildeToIdeal_bijective).1 (Subsingleton.elim _ _)

-- In the zero setup, the counit misses `(0, 1)` in the product algebra.
example : ¬ IsIso ((Algebra.shriekShriekAdj (zero ℤ)).counit.app (CommAlgCat.of ℤ (ℤ × ℤ))) := by
  rw [Algebra.isIso_shriekShriekAdj_counit_app_iff]
  intro h
  obtain ⟨x, hx⟩ := h.surjective ((0, 1) : ℤ × ℤ)
  obtain ⟨v, rfl⟩ := (algebraMap_shriekShriek_zero_bijective (ℤ × ℤ)).surjective x
  rw [AlgHom.commutes, Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at hx
  exact zero_ne_one ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))
