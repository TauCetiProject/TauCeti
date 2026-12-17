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

Over a commutative ring, the tensor power of a commutative Hopf algebra indexed
by a finite type has one factor for each index. A function on indices sends each
source factor to the target factor at its image. The induced coalgebra map
transports comodule coactions by corestriction in categorical Hecke data.

## Main results

* `CommHopfAlgCat.tensorPower`: the tensor power indexed by a finite type.
* `CommHopfAlgCat.tensorPower_of_isEmpty`: the tensor power over an empty type is the base ring.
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
* The binary product map and extensionality lemmas in
  `Mathlib.RingTheory.TensorProduct.Maps`.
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
      have hProduct : (liftFactors H B (n + 1) g).toAlgHom =
          Algebra.TensorProduct.productMap (g 0).toAlgHom tail.toAlgHom := by
        -- Unfold the successor lift to expose its binary tensor product map.
        change ((Bialgebra.mulBialgHom R B).comp
          (Bialgebra.TensorProduct.map (g 0) tail)).toAlgHom = _
        rw [BialgHom.comp_toAlgHom, Bialgebra.mulBialgHom_toAlgHom,
          Bialgebra.TensorProduct.map_toAlgHom, ← Algebra.TensorProduct.productMap_eq_comp_map]
      cases i using Fin.cases with
      | zero =>
          -- Unfold the zero factor to the left inclusion.
          change liftFactors H B (n + 1) g
            (includeLeft (H₂ := finPower H n) a) = g 0 a
          rw [includeLeft_apply]
          calc
            _ = Algebra.TensorProduct.productMap (g 0).toAlgHom tail.toAlgHom
                (a ⊗ₜ[R] 1) :=
              congrArg (fun m : (H ⊗[R] finPower H n) →ₐ[R] B => m (a ⊗ₜ[R] 1)) hProduct
            _ = _ := Algebra.TensorProduct.productMap_left_apply (g 0).toAlgHom tail.toAlgHom a
      | succ j =>
          -- Unfold the successor factor to the right inclusion of a tail factor.
          change liftFactors H B (n + 1) g
            (includeRight (H₁ := H) (finFactor H n j a)) = g j.succ a
          rw [includeRight_apply]
          calc
            _ = Algebra.TensorProduct.productMap (g 0).toAlgHom tail.toAlgHom
                (1 ⊗ₜ[R] finFactor H n j a) :=
              congrArg (fun m : (H ⊗[R] finPower H n) →ₐ[R] B =>
                m (1 ⊗ₜ[R] finFactor H n j a)) hProduct
            _ = tail (finFactor H n j a) :=
              Algebra.TensorProduct.productMap_right_apply (g 0).toAlgHom tail.toAlgHom _
            _ = _ := ih (fun k => g k.succ) j a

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
      -- Expose the tensor product in the types so the extensionality lemma can match it.
      change (H ⊗[R] finPower H n) →ₐc[R] B at f g
      have hr : f.comp (includeRight (H₁ := H)) = g.comp includeRight := by
        apply ih
        intro i a
        -- The successor factor is the tail factor followed by the right inclusion.
        exact h i.succ a
      apply BialgHom.coe_toAlgHom_injective
      apply Algebra.TensorProduct.ext
      · rw [← includeLeft_toAlgHom]
        -- The zero factor is the left inclusion.
        exact AlgHom.ext fun a => h 0 a
      · rw [← includeRight_toAlgHom]
        exact AlgHom.ext fun b => BialgHom.congr_fun hr b

/-- The ordered tensor power with one copy of `H` per index and `R` as the empty power.
The count comes from `Fintype.ofFinite I`, and `tensorPowerFactor` labels the factors
using `Fintype.equivFin` for that same finite type instance. -/
noncomputable def tensorPower (I : Type*) [Finite I] : CommHopfAlgCat.{u} R :=
  finPower H (@Fintype.card I (Fintype.ofFinite I))

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- The tensor power indexed by an empty type is the base ring. -/
theorem tensorPower_of_isEmpty [IsEmpty I] : tensorPower H I = of R R := by
  have hcard : @Fintype.card I (Fintype.ofFinite I) = 0 := by simp
  -- `tensorPower` uses this cardinality, and `finPower` starts at the base ring.
  exact congrArg (finPower H) hcard

/-- Include the copy of the Hopf algebra at index `i`. -/
noncomputable def tensorPowerFactor (i : I) : H →ₐc[R] tensorPower H I :=
  finFactor H _ ((@Fintype.equivFin I (Fintype.ofFinite I)) i)

/-- Morphisms from a finite tensor power agree if they agree on each indexed factor. -/
theorem tensorPower_hom_ext {B : CommHopfAlgCat.{u} R} {f g : tensorPower H I ⟶ B}
    (h : ∀ i a, f.hom (tensorPowerFactor H i a) = g.hom (tensorPowerFactor H i a)) :
    f = g := by
  apply hom_ext
  refine finPower_ext H B (@Fintype.card I (Fintype.ofFinite I)) (f := f.hom) (g := g.hom) ?_
  let e := @Fintype.equivFin I (Fintype.ofFinite I)
  -- Transfer factor agreement from the original indices to the ordered indices.
  refine (Equiv.forall_congr_right e).mp ?_
  exact h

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
  calc
    _ = g (e.symm (e i)) a :=
      liftFactors_factor H B _ (fun j => g (e.symm j)) (e i) a
    _ = _ := by rw [Equiv.symm_apply_apply]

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
  calc
    _ = tensorPowerFactor H i a := reindex_factor H (id : I → I) i a
    _ = _ := by rw [CommHopfAlgCat.id_apply]

/-- Reindexing along a composite agrees with successive reindexing. -/
@[simp]
theorem reindex_comp (f : I → J) (g : J → K) :
    reindex H (g ∘ f) = reindex H f ≫ reindex H g := by
  apply tensorPower_hom_ext H
  intro i a
  calc
    _ = tensorPowerFactor H (g (f i)) a := reindex_factor H (g ∘ f) i a
    _ = (reindex H g).hom (tensorPowerFactor H (f i) a) :=
      (reindex_factor H g (f i) a).symm
    _ = _ := by rw [hom_comp, BialgHom.comp_apply, reindex_factor H f i a]

end CommHopfAlgCat
