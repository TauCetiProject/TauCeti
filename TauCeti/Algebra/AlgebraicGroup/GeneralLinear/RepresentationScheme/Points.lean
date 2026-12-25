/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic

/-!
# Points of the representation scheme of the general linear group

Let `Γ` be a group with a finite generating family. The points of the representation scheme
`Hom(Γ, GLₙ)` with values in a commutative algebra `B` are the homomorphisms from `Γ` to the group
of invertible matrices over `B`.

## Main declarations

* `TauCeti.GeneralLinear.representationEquiv`: algebra homomorphisms from the representing algebra
  to `B` are homomorphisms `Γ →* GLₙ(B)`.
* `TauCeti.GeneralLinear.representationEquiv_comp`: this is natural in `B`.
* `TauCeti.GeneralLinear.map_representationEquiv_symm`: the algebra homomorphism attached to `ρ`
  carries the universal matrices to the values of `ρ`.
-/

public section

open Matrix

namespace TauCeti

namespace GeneralLinear

open RepresentationScheme

variable {R : Type*} [CommRing R] (n : ℕ)
  {Γ S : Type*} [Group Γ] [DecidableEq S] [Fintype S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤) {B C : Type*} [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C]

/-- **The points of `Hom(Γ, GLₙ)`.** Algebra homomorphisms from the representing algebra to a
commutative algebra `B` are the homomorphisms from `Γ` to `GLₙ(B)`. -/
noncomputable def representationEquiv :
    (RepresentationAlgebra R (coordinateHopfAlgebra R n) s →ₐ[R] B) ≃ (Γ →* GL (Fin n) B) :=
  (homEquiv hs).trans (pointsMulEquiv n).monoidHomCongrRightEquiv

/-- The matrices attached to a point are those of the points of `GLₙ` attached to it. -/
theorem representationEquiv_apply
    (f : RepresentationAlgebra R (coordinateHopfAlgebra R n) s →ₐ[R] B) (γ : Γ) :
    representationEquiv n hs f γ = pointsMulEquiv n (homEquiv hs f γ) := (rfl)

/-- The points of `Hom(Γ, GLₙ)` are natural in the value algebra. -/
theorem representationEquiv_comp (φ : B →ₐ[R] C)
    (f : RepresentationAlgebra R (coordinateHopfAlgebra R n) s →ₐ[R] B) (γ : Γ) :
    representationEquiv n hs (φ.comp f) γ =
      GeneralLinearGroup.map (φ : B →+* C) (representationEquiv n hs f γ) := by
  rw [representationEquiv_apply, homEquiv_comp, representationEquiv_apply, MonoidHom.comp_apply,
    pointsMulEquiv_mapValue]

/-- **The universal property of the universal matrices.** The algebra homomorphism attached to a
homomorphism `ρ : Γ →* GLₙ(B)` carries the universal matrix at `γ` to `ρ γ`. -/
@[simp]
theorem map_representationEquiv_symm (ρ : Γ →* GL (Fin n) B) (γ : Γ) :
    GeneralLinearGroup.map (((representationEquiv n hs).symm ρ : RepresentationAlgebra R
      (coordinateHopfAlgebra R n) s →ₐ[R] B) : _ →+* B)
        (representationEquiv n hs (AlgHom.id R _) γ) = ρ γ := by
  rw [← representationEquiv_comp, AlgHom.comp_id, Equiv.apply_symm_apply]

end GeneralLinear

end TauCeti
