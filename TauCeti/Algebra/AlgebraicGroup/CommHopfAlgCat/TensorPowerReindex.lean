/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Reindexing finite tensor powers of commutative Hopf algebras

Over a commutative ring, a finite tensor power has one copy of the Hopf algebra per index.
A function on indices sends each source factor to the target factor at its image.
Corestriction along the induced coalgebra map transports comodule coactions in categorical
Hecke data.

## Main results

* `CommHopfAlgCat.tensorPower`: the tensor power indexed by a finite type.
* `CommHopfAlgCat.tensorPower_of_isEmpty`: the empty tensor power is the base ring.
* `CommHopfAlgCat.tensorPowerFactor`: the inclusion of an indexed factor.
* `CommHopfAlgCat.tensorPower_hom_ext`: morphisms are determined by their factor maps.
* `CommHopfAlgCat.tensorPowerLift`: extend a family of factor maps to the tensor power.
* `CommHopfAlgCat.tensorPowerLift_factor`: the lift restricts to the given factor maps.
* `CommHopfAlgCat.reindex`: the morphism induced by a function on indices.
* `CommHopfAlgCat.reindex_factor`: reindexing sends each factor to its image factor.
* `CommHopfAlgCat.reindex_id`: reindexing along the identity gives the identity morphism.
* `CommHopfAlgCat.reindex_comp`: reindexing preserves composition.

## References

* The binary tensor product of Hopf algebras in
  `Mathlib.RingTheory.HopfAlgebra.TensorProduct`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R)

open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight
  includeLeft_apply includeRight_apply includeLeft_toAlgHom includeRight_toAlgHom)

/-- The tensor power ordered by `Fin n`, with the base ring as the empty power. -/
private noncomputable def finPower : ℕ → CommHopfAlgCat.{u} R
  | 0 => of R R
  | n + 1 => of R (H ⊗[R] finPower n)

/-- Include one factor into the ordered tensor power. -/
private noncomputable def finFactor : (n : ℕ) → Fin n → H →ₐc[R] finPower H n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
      Fin.cases includeLeft (fun j => includeRight.comp (finFactor n j)) i

/-- Extend a family of factor maps by multiplying their images. -/
private noncomputable def liftFactors (B : CommHopfAlgCat.{u} R) :
    (n : ℕ) → (Fin n → H →ₐc[R] B) → finPower H n →ₐc[R] B
  | 0, _ => Bialgebra.unitBialgHom R B
  | n + 1, g =>
      (Bialgebra.mulBialgHom R B).comp
        (Bialgebra.TensorProduct.map (g 0) (liftFactors B n (fun i => g i.succ)))

/-- The extension of a family of maps restricts to the given map on each factor. -/
private theorem liftFactors_factor (B : CommHopfAlgCat.{u} R) :
    ∀ (n : ℕ) (g : Fin n → H →ₐc[R] B) (i : Fin n) (a : H),
      liftFactors H B n g (finFactor H n i a) = g i a := by
  intro n
  induction n with
  | zero =>
      intro g i
      exact Fin.elim0 i
  | succ n ih =>
      intro g i a
      let tail := liftFactors H B n (fun j => g j.succ)
      have hproduct : (liftFactors H B (n + 1) g).toAlgHom =
          Algebra.TensorProduct.productMap (g 0).toAlgHom tail.toAlgHom := by
        rw [liftFactors, BialgHom.comp_toAlgHom, Bialgebra.mulBialgHom_toAlgHom,
          Bialgebra.TensorProduct.map_toAlgHom, Algebra.TensorProduct.productMap_eq_comp_map]
      cases i using Fin.cases with
      | zero =>
          -- Reduce the private factor at zero and expose the underlying algebra map.
          change (liftFactors H B (n + 1) g).toAlgHom
            (includeLeft (H₂ := finPower H n) a) = g 0 a
          rw [hproduct, includeLeft_apply]
          exact Algebra.TensorProduct.productMap_left_apply (g 0).toAlgHom tail.toAlgHom a
      | succ j =>
          -- Reduce the private factor at a successor to the right inclusion.
          change (liftFactors H B (n + 1) g).toAlgHom
            (includeRight (H₁ := H) (finFactor H n j a)) = g j.succ a
          rw [hproduct, includeRight_apply]
          exact (Algebra.TensorProduct.productMap_right_apply (g 0).toAlgHom tail.toAlgHom
            (finFactor H n j a)).trans (ih (fun k => g k.succ) j a)

/-- Two maps from an ordered tensor power agree if they agree on every factor. -/
private theorem finPower_ext (B : CommHopfAlgCat.{u} R) :
    ∀ (n : ℕ) {f g : finPower H n →ₐc[R] B},
      (∀ i a, f (finFactor H n i a) = g (finFactor H n i a)) → f = g := by
  intro n
  induction n with
  | zero =>
      intro f g _
      exact BialgHom.ext_of_ring
  | succ n ih =>
      intro f g h
      -- Expose the successor tensor product in the types of the maps for extensionality.
      change (H ⊗[R] finPower H n) →ₐc[R] B at f g
      have hr : f.comp (includeRight (H₁ := H)) = g.comp includeRight := by
        apply ih
        intro i a
        exact h i.succ a
      apply BialgHom.coe_toAlgHom_injective
      apply Algebra.TensorProduct.ext
      · rw [← includeLeft_toAlgHom]
        exact AlgHom.ext fun a => h 0 a
      · rw [← includeRight_toAlgHom]
        exact AlgHom.ext fun b => BialgHom.congr_fun hr b

/-- The ordered tensor power with one copy of `H` per index of the finite type `I`.
`Fintype.ofFinite` supplies the count, and `tensorPowerFactor` uses `Fintype.equivFin`
to label the factors. -/
noncomputable def tensorPower (I : Type*) [Finite I] : CommHopfAlgCat.{u} R :=
  finPower H (@Fintype.card I (Fintype.ofFinite I))

/-- The tensor power over an empty index type is the base ring. -/
@[simp]
theorem tensorPower_of_isEmpty {I : Type*} [IsEmpty I] : tensorPower H I = of R R := by
  simp only [tensorPower, Fintype.card_eq_zero, finPower]

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- Include the copy of the Hopf algebra at index `i`. -/
noncomputable def tensorPowerFactor (i : I) : H →ₐc[R] tensorPower H I :=
  finFactor H _ (@Fintype.equivFin I (Fintype.ofFinite I) i)

/-- Morphisms from a finite tensor power agree if they agree on each indexed factor. -/
theorem tensorPower_hom_ext {B : CommHopfAlgCat.{u} R} {f g : tensorPower H I ⟶ B}
    (h : ∀ i a, f.hom (tensorPowerFactor H i a) = g.hom (tensorPowerFactor H i a)) :
    f = g := by
  apply hom_ext
  refine finPower_ext H B (@Fintype.card I (Fintype.ofFinite I)) (f := f.hom) (g := g.hom) ?_
  exact ((@Fintype.equivFin I (Fintype.ofFinite I)).forall_congr_right
    (q := fun j => ∀ a, f.hom (finFactor H _ j a) = g.hom (finFactor H _ j a))).mp h

/-- Extend a family of factor maps to a morphism from the finite tensor power. -/
noncomputable def tensorPowerLift {B : CommHopfAlgCat.{u} R} (g : I → H →ₐc[R] B) :
    tensorPower H I ⟶ B :=
  ⟨liftFactors H B _ (fun j => g ((@Fintype.equivFin I (Fintype.ofFinite I)).symm j))⟩

/-- The lift restricts to the specified map on each factor. -/
@[simp]
theorem tensorPowerLift_factor {B : CommHopfAlgCat.{u} R} (g : I → H →ₐc[R] B)
    (i : I) (a : H) :
    (tensorPowerLift H g).hom (tensorPowerFactor H i a) = g i a := by
  let e := @Fintype.equivFin I (Fintype.ofFinite I)
  simpa only [tensorPowerLift, tensorPowerFactor, Equiv.symm_apply_apply] using
    (liftFactors_factor H B _ (fun j => g (e.symm j)) (e i) a)

/-- Send the factor at `i` to the factor at `f i`. -/
noncomputable def reindex (f : I → J) : tensorPower H I ⟶ tensorPower H J :=
  tensorPowerLift H (tensorPowerFactor H ∘ f)

/-- Reindexing carries the inclusion at `i` to the inclusion at `f i`. -/
@[simp]
theorem reindex_factor (f : I → J) (i : I) (a : H) :
    (reindex H f).hom (tensorPowerFactor H i a) = tensorPowerFactor H (f i) a := by
  simpa only [reindex, Function.comp_apply] using
    (tensorPowerLift_factor H (tensorPowerFactor H ∘ f) i a)

/-- Reindexing along the identity function gives the identity Hopf algebra morphism. -/
@[simp]
theorem reindex_id : reindex H (id : I → I) = 𝟙 (tensorPower H I) := by
  apply tensorPower_hom_ext H
  intro i a
  exact reindex_factor H id i a

/-- Reindexing along a composite agrees with successive reindexing. -/
@[simp]
theorem reindex_comp (f : I → J) (g : J → K) :
    reindex H (g ∘ f) = reindex H f ≫ reindex H g := by
  apply tensorPower_hom_ext H
  intro i a
  simp only [hom_comp, BialgHom.coe_comp, reindex_factor, Function.comp_apply]

end CommHopfAlgCat
