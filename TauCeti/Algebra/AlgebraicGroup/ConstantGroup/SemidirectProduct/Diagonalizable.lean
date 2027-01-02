/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Conjugacy
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism

/-!
# Conjugacy of points of a diagonalizable normal factor

Let a finite group `Γ` act on a commutative group `G` by `β : Γ →* MulAut G`, and let
`J = D(G) ⋊ Γ_R`. Let `χ` and `ψ` be points of `D(G)` with `χ g ≠ ψ g`.

## Main results

* `MonoidHom.ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single_ne`: the
  coordinate `g`, extended by zero to `J`, separates `χ` from `ψ`.
* `MonoidHom.conjugationInvariants_apply_coordinateInl_inv`: if an element of `Γ` inverts `G`, the
  invariant functions on `J` take the same value on a point of `D(G)` and on its inverse.

## References

* A. Borel, *Automorphic L-functions*, §2, for the semidirect product.
* `MonoidHom.pointsMulEquiv_pointsAction_diagonalizableAction` gives the action on points of `D(G)`.
-/

public section

open TauCeti TauCeti.CommHopfAlgCat TauCeti.ConstantGroup TauCeti.DiagonalizableGroup WithConv

universe u

namespace MonoidHom

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
  {A : Type u} [CommRing A] [Algebra R A] {G : Type u} [CommGroup G] (β : Γ →* MulAut G)

/-- The coordinate `g`, extended by zero, separates the points `χ` and `ψ` if `χ g ≠ ψ g`. -/
theorem ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single_ne [DecidableEq Γ]
    {χ ψ : G →* Aˣ} {g : G} (hg : χ g ≠ ψ g) :
    let ρ := β.diagonalizableAction R
    let i := BialgHom.mapDomain (A := A) (action ρ).coordinateInl.hom
    let x := (semidirectProductAlgEquiv ρ).symm (Pi.single 1 (MonoidAlgebra.single g 1))
    (i ((pointsMulEquiv (R := R)).symm χ)).ofConv x ≠
      (i ((pointsMulEquiv (R := R)).symm ψ)).ofConv x := by
  intro ρ i x
  have value (ω : G →* Aˣ) : (i ((pointsMulEquiv (R := R)).symm ω)).ofConv x = ω g :=
    (ρ.ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single _ _).trans
      (by rw [pointsMulEquiv_symm_apply, ofConv_toConv, point_single_one])
  simpa only [value] using Units.val_injective.ne hg

/-- If an element of `Γ` inverts `G`, then each conjugation-invariant function on `D(G) ⋊ Γ` takes
the same value on a point of `D(G)` and on its inverse. -/
theorem conjugationInvariants_apply_coordinateInl_inv {γ : Γ} (hγ : β γ = MulEquiv.inv G)
    (n : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    let ρ := β.diagonalizableAction R
    ∀ F ∈ HopfAlgebra.conjugationInvariants R (action ρ).coordinateHopfAlgebra,
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n⁻¹).ofConv F =
        (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv F := by
  intro ρ F hF
  have hinv : pointsAction ρ A γ n = n⁻¹ := by
    refine (pointsMulEquiv (R := R)).injective (MonoidHom.ext fun a ↦ ?_)
    rw [pointsMulEquiv_pointsAction_diagonalizableAction, map_inv]
    simp [hγ]
  rw [← hinv]
  exact ρ.conjugationInvariants_apply_coordinateInl_pointsAction hF γ n

end MonoidHom
