/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.BaseChange

/-!
# Base change of the scheme of representations in `GLₙ`

Let `Γ` be a group with a finite generating family `s`, and let `K` be a commutative algebra over a
commutative ring `R`. The scheme of representations of `Γ` in `GLₙ` over `R` has as its base change
to `K` the scheme of representations of `Γ` in `GLₙ` over `K`. This is the base change of a
representation scheme (`TauCeti.RepresentationScheme.baseChangeEquiv`) together with the
identification of the coordinate Hopf algebra of `GLₙ` over `K` with the base change of that over
`R` (`TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv`).

## Main definitions

* `TauCeti.GeneralLinear.representationAlgebraBaseChangeEquiv`: the isomorphism of representing
  algebras.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

open RepresentationScheme

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (n : ℕ) {Γ S : Type*} [Group Γ]
  [Fintype S] [DecidableEq S] {s : S → Γ} (hs : Subgroup.closure (Set.range s) = ⊤)

/-- **The scheme of representations in `GLₙ` commutes with base change**: the base change to `K` of
the representing algebra over `R` is the representing algebra over `K`. -/
noncomputable def representationAlgebraBaseChangeEquiv :
    K ⊗[R] RepresentationAlgebra R (coordinateHopfAlgebra R n) s ≃ₐ[K]
      RepresentationAlgebra K (coordinateHopfAlgebra K n) s :=
  (baseChangeEquiv K hs).trans
    (mapEquiv hs hs (.refl Γ) (coordinateHopfAlgebraBaseChangeBialgEquiv R K n))

/-- The base change isomorphism on the values of the universal homomorphism. -/
@[simp↓]
theorem representationAlgebraBaseChangeEquiv_one_tmul (γ : Γ) (a : coordinateHopfAlgebra R n) :
    representationAlgebraBaseChangeEquiv R K n hs
        (1 ⊗ₜ (universalHom R (coordinateHopfAlgebra R n) hs γ).ofConv a) =
      (universalHom K (coordinateHopfAlgebra K n) hs γ).ofConv
        (coordinateHopfAlgebraBaseChangeBialgEquiv R K n (1 ⊗ₜ a)) := by
  rw [representationAlgebraBaseChangeEquiv, AlgEquiv.trans_apply, baseChangeEquiv_one_tmul,
    mapEquiv_universalHom, MulEquiv.refl_apply]

/-- The inverse of the base change isomorphism on the values of the universal homomorphism. -/
@[simp↓]
theorem representationAlgebraBaseChangeEquiv_symm_universalHom (γ : Γ)
    (a : coordinateHopfAlgebra R n) :
    (representationAlgebraBaseChangeEquiv R K n hs).symm
        ((universalHom K (coordinateHopfAlgebra K n) hs γ).ofConv
          (coordinateHopfAlgebraBaseChangeBialgEquiv R K n (1 ⊗ₜ a))) =
      1 ⊗ₜ (universalHom R (coordinateHopfAlgebra R n) hs γ).ofConv a :=
  (AlgEquiv.symm_apply_eq _).2 (representationAlgebraBaseChangeEquiv_one_tmul R K n hs γ a).symm

end TauCeti.GeneralLinear
