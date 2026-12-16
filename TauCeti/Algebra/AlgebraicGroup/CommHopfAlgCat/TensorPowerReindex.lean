/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Algebra.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic

/-!
# Reindexing finite tensor powers of commutative Hopf algebras

A finite tensor power has one factor for each element of its index type.
A function sends each source factor into the target factor at its image.
Corestriction composes a comodule's coaction with the resulting coalgebra map
on the coalgebra factor.

## Main results

* `CommHopfAlgCat.tensorPower`: the tensor power indexed by a finite type.
* `CommHopfAlgCat.tensorPowerFactor`: the inclusion of an indexed factor.
* `CommHopfAlgCat.reindex`: the Hopf algebra morphism induced by a function.
* `CommHopfAlgCat.reindex_factor`: reindexing sends each factor to its image factor.
* `CommHopfAlgCat.reindex_id`: reindexing by the identity is the identity morphism.
* `CommHopfAlgCat.reindex_comp`: reindexing preserves composition.
* `CommHopfAlgCat.pullFunctor`: corestriction of finitely generated comodules.

## References

* The binary tensor product of Hopf algebras in
  `Mathlib.RingTheory.HopfAlgebra.TensorProduct`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{u} R)

open TauCeti.Bialgebra.TensorProduct (includeLeft includeRight
  includeLeft_apply includeRight_apply)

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
      cases i using Fin.cases with
      | zero =>
          change Bialgebra.mulBialgHom R B
            (Bialgebra.TensorProduct.map (g 0) tail
              (includeLeft (H₂ := finPower H n) a)) = g 0 a
          rw [includeLeft_apply, Bialgebra.TensorProduct.map_tmul,
            Bialgebra.coe_mulBialgHom, LinearMap.mul'_apply, map_one, mul_one]
      | succ i =>
          change Bialgebra.mulBialgHom R B
            (Bialgebra.TensorProduct.map (g 0) tail
              (includeRight (H₁ := H) (finFactor H n i a))) = g i.succ a
          rw [includeRight_apply, Bialgebra.TensorProduct.map_tmul,
            Bialgebra.coe_mulBialgHom, LinearMap.mul'_apply, map_one, one_mul]
          exact ih (fun j => g j.succ) i a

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
      let left : H →ₐc[R] finPower H (n + 1) := includeLeft
      let right : finPower H n →ₐc[R] finPower H (n + 1) := includeRight
      have hr : f.comp right = g.comp right := by
        apply ih
        intro i a
        exact h i.succ a
      apply BialgHom.coe_toAlgHom_injective
      apply Algebra.TensorProduct.ext'
      intro a b
      have hl : f (left a) = g (left a) := h 0 a
      have hb : f (right b) = g (right b) := BialgHom.congr_fun hr b
      have ht : (includeLeft (H₂ := finPower H n) a : H ⊗[R] finPower H n) *
          includeRight (H₁ := H) b = a ⊗ₜ[R] b := by
        rw [includeLeft_apply, includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
      change f (a ⊗ₜ[R] b) = g (a ⊗ₜ[R] b)
      calc
        f (a ⊗ₜ[R] b) = f (left a * right b) :=
          congrArg (fun x : finPower H (n + 1) => f x) ht.symm
        _ = g (left a * right b) := by simp only [map_mul, hl, hb]
        _ = g (a ⊗ₜ[R] b) :=
          congrArg (fun x : finPower H (n + 1) => g x) ht

/-- The tensor power indexed by `I`, using a chosen enumeration of `I`. -/
noncomputable def tensorPower (I : Type*) [Finite I] : CommHopfAlgCat.{u} R :=
  finPower H (Nat.card I)

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- Include the copy of the Hopf algebra at index `i`. -/
noncomputable def tensorPowerFactor (i : I) : H →ₐc[R] tensorPower H I :=
  finFactor H (Nat.card I) (Finite.equivFin I i)

/-- Maps from a finite tensor power are determined by their values on the indexed factors. -/
private theorem tensorPower_ext {B : CommHopfAlgCat.{u} R}
    {f g : tensorPower H I →ₐc[R] B}
    (h : ∀ i a, f (tensorPowerFactor H i a) = g (tensorPowerFactor H i a)) :
    f = g := by
  refine finPower_ext H B (Nat.card I) (f := f) (g := g) ?_
  intro j a
  let e := Finite.equivFin I
  have he : e (e.symm j) = j := e.apply_symm_apply j
  rw [← he]
  exact h (e.symm j) a

/-- Send the factor at `i` to the factor at `f i`. -/
noncomputable def reindex (f : I → J) : tensorPower H I ⟶ tensorPower H J :=
  ⟨liftFactors H (tensorPower H J) (Nat.card I)
    (fun j => tensorPowerFactor H (f ((Finite.equivFin I).symm j)))⟩

/-- Reindexing carries the inclusion at `i` to the inclusion at `f i`. -/
theorem reindex_factor (f : I → J) (i : I) (a : H) :
    (reindex H f).hom (tensorPowerFactor H i a) = tensorPowerFactor H (f i) a := by
  change liftFactors H (tensorPower H J) (Nat.card I)
    (fun j => tensorPowerFactor H (f ((Finite.equivFin I).symm j)))
    (finFactor H (Nat.card I) (Finite.equivFin I i) a) = _
  rw [liftFactors_factor, Equiv.symm_apply_apply]

/-- Reindexing by the identity function gives the identity Hopf algebra morphism. -/
theorem reindex_id : reindex H (id : I → I) = 𝟙 (tensorPower H I) := by
  apply hom_ext
  apply tensorPower_ext H
  intro i a
  exact reindex_factor H id i a

/-- Reindexing by a composite agrees with successive reindexing. -/
theorem reindex_comp (f : I → J) (g : J → K) :
    reindex H (g ∘ f) = reindex H f ≫ reindex H g := by
  apply hom_ext
  apply tensorPower_ext H
  intro i a
  change (reindex H (g ∘ f)).hom (tensorPowerFactor H i a) =
    (reindex H g).hom ((reindex H f).hom (tensorPowerFactor H i a))
  calc
    _ = tensorPowerFactor H (g (f i)) a := reindex_factor H (g ∘ f) i a
    _ = _ := by rw [reindex_factor H f, reindex_factor H g]

/-- Corestrict finitely generated comodules along the reindexing map. -/
noncomputable def pullFunctor (f : I → J) :
    TauCeti.FGComoduleCat.{u, u, w} R (tensorPower H I) ⥤
      TauCeti.FGComoduleCat.{u, u, w} R (tensorPower H J) :=
  TauCeti.FGComoduleCat.corestrict (reindex H f).hom.toCoalgHom

end CommHopfAlgCat
