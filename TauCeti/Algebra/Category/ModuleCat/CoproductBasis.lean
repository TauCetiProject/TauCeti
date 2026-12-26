/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.OrzechProperty

/-!
# Bases from coproduct decompositions of modules

A family of linear maps `g i : Z i ⟶ Y` exhibits `Y` as the coproduct of the modules `Z i` when
`Sigma.desc g : ∐ Z ⟶ Y` is an isomorphism. Then bases of the `Z i` are carried by the `g i` to a
basis of `Y` (`ModuleCat.basisOfIsIsoSigmaDesc`). When every `Z i` is free of rank one over a
commutative ring, a generator of each `Z i` gives a basis of `Y` indexed by `i`
(`ModuleCat.exists_basis_of_isIso_sigmaDesc`). This is how the relative homology of an attachment of
cells, presented as a coproduct of the homologies of the disk pairs, acquires a basis of images of
fundamental classes.

## Main definitions

* `ModuleCat.basisOfIsIsoSigmaDesc`: the images of bases of the summands form a basis.

## Main results

* `ModuleCat.exists_basis_of_isIso_sigmaDesc`: the images of generators of free summands of rank one
  form a basis.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

universe u v w

namespace ModuleCat

variable {R : Type u} [Ring R] {ι : Type v} {Z : ι → ModuleCat.{max v w} R}
  {Y : ModuleCat.{max v w} R} [HasCoproduct Z]
  (g : ∀ i, Z i ⟶ Y) [IsIso (Sigma.desc g)]

/-- **Bases of the summands give a basis of a coproduct.** If the maps `g i : Z i ⟶ Y` exhibit `Y`
as the coproduct of the modules `Z i`, the images under the `g i` of bases of the `Z i` form a basis
of `Y`. -/
def basisOfIsIsoSigmaDesc {κ : ι → Type*} (b : ∀ i, Basis (κ i) R (Z i)) :
    Basis (Σ i, κ i) R Y :=
  letI := Classical.decEq ι
  (DFinsupp.basis b).map ((coprodIsoDirectSum Z).symm ≪≫ asIso (Sigma.desc g)).toLinearEquiv

/-- The basis `ModuleCat.basisOfIsIsoSigmaDesc` consists of the images of the bases of the
summands. -/
@[simp]
theorem basisOfIsIsoSigmaDesc_apply {κ : ι → Type*} (b : ∀ i, Basis (κ i) R (Z i))
    (j : Σ i, κ i) : basisOfIsIsoSigmaDesc g b j = (g j.1).hom (b j.1 j.2) := by
  classical
  have hb : DFinsupp.basis b j = DirectSum.lof R ι (fun i ↦ Z i) j.1 (b j.1 j.2) := by
    rw [Basis.apply_eq_iff]
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine (DFinsupp.mapRange_single (hf := fun i ↦ map_zero _)).trans ?_
    simp
  have hι : (coprodIsoDirectSum Z).inv.hom (DirectSum.lof R ι (fun i ↦ Z i) j.1 (b j.1 j.2)) =
      (Sigma.ι Z j.1).hom (b j.1 j.2) :=
    congr(($(lof_coprodIsoDirectSum_inv (Z := Z) j.1)).hom (b j.1 j.2))
  rw [basisOfIsIsoSigmaDesc, Basis.map_apply, hb]
  refine (congrArg (Sigma.desc g).hom hι).trans ?_
  exact congr(($(Sigma.ι_comp_desc g j.1)).hom (b j.1 j.2))

/-- **Generators of free summands of rank one form a basis.** Let the maps `g i : Z i ⟶ Y` exhibit
`Y` as the coproduct of modules `Z i` isomorphic to the ring `R`, which satisfies the Orzech
property, such as a commutative ring. If `δ i` generates `Z i` for every `i`, the images
`g i (δ i)` form a basis of `Y`. -/
theorem exists_basis_of_isIso_sigmaDesc [OrzechProperty R] (e : ∀ i, Z i ≃ₗ[R] R)
    {δ : ∀ i, Z i} (hδ : ∀ i, (R ∙ δ i) = ⊤) :
    ∃ B : Basis ι R Y, ∀ i, B i = (g i).hom (δ i) := by
  -- Multiples of a generator of a module isomorphic to `R` are uniquely represented.
  have hbij (i : ι) : Function.Bijective (LinearMap.toSpanSingleton R (Z i) (δ i)) := by
    have hsurj : Function.Surjective (LinearMap.toSpanSingleton R (Z i) (δ i)) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, hδ i]
    refine ⟨?_, hsurj⟩
    have := OrzechProperty.injective_of_surjective_endomorphism
      ((e i).toLinearMap ∘ₗ LinearMap.toSpanSingleton R (Z i) (δ i)) ((e i).surjective.comp hsurj)
    exact Function.Injective.of_comp this
  let b (i : ι) : Basis Unit R (Z i) :=
    (Basis.singleton Unit R).map (LinearEquiv.ofBijective _ (hbij i))
  refine ⟨(basisOfIsIsoSigmaDesc g b).reindex (Equiv.sigmaPUnit ι), fun i ↦ ?_⟩
  simp [b]

end ModuleCat
