/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent

/-!
# The Maurer–Cartan equation on scalar extensions of the Lie algebra

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra, and let `D` be an `R`-derivation of a
commutative `R`-algebra `B`. The tangent vectors of `G` with values in `B` are the elements of
`B ⊗[R] 𝔤` (`Derivation.tangentScalarExtensionEquiv`), and `D ⊗ 𝔤` is their derivative along `D`
(`Derivation.tangentScalarExtensionEquiv_ofDerivation`). This file reads the calculus of the
logarithmic derivative on `B ⊗[R] 𝔤`:

* the logarithmic derivative `dlog g = (D g) g⁻¹` of `g ∈ G(B)` is an element of `B ⊗[R] 𝔤`
  (`Derivation.scalarExtensionLogDeriv`), a crossed homomorphism for the adjoint action and natural
  in `(B, D)` and in the group;
* it is linear in `D` (`Derivation.scalarExtensionLogDerivLinearMap`) and flat
  (`Derivation.scalarExtensionLogDeriv_lie`);
* the adjoint action satisfies the **Maurer–Cartan equation**
  `(D ⊗ 𝔤) (Ad g u) = Ad g ((D ⊗ 𝔤) u) + ⁅dlog g, Ad g u⁆`
  (`Derivation.rTensor_derivation_adjointLieAut`).

For `B = R⸨t⸩` and `D = d/dt` this is the calculus of loops acting on the formal currents
`𝔤⸨t⸩`, and for `B = S⸨t⸩`, with `S` a commutative `R`-algebra, that of loops with coefficients
in `S`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Derivation

open TauCeti

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "e" => tangentScalarExtensionEquiv (R := R) (A := H) (B := B)
local notation "Ad" => adjointLieAut R H B

/-- **The logarithmic derivative** `dlog g = (D g) g⁻¹` of a point `g ∈ G(B)` along `D`, the right
logarithmic derivative `Derivation.pointRightLogDeriv` as an element of `B ⊗[R] 𝔤`. -/
def scalarExtensionLogDeriv (g : WithConv (H →ₐ[R] B)) : B ⊗[R] 𝔤 :=
  (e).symm (D.pointRightLogDeriv g)

/-- The logarithmic derivative in `B ⊗[R] 𝔤` is the right logarithmic derivative. -/
@[simp]
theorem tangentScalarExtensionEquiv_scalarExtensionLogDeriv (g : WithConv (H →ₐ[R] B)) :
    e (D.scalarExtensionLogDeriv g) = D.pointRightLogDeriv g :=
  LinearEquiv.apply_symm_apply _ _

/-- The logarithmic derivative of a fixed point `g ∈ G(B)`, as a `B`-linear map in the
derivation. -/
def scalarExtensionLogDerivLinearMap (g : WithConv (H →ₐ[R] B)) :
    Derivation R B B →ₗ[B] B ⊗[R] 𝔤 :=
  (e).symm.toLinearMap ∘ₗ pointRightLogDerivLinearMap g

@[simp]
theorem scalarExtensionLogDerivLinearMap_apply (g : WithConv (H →ₐ[R] B)) :
    scalarExtensionLogDerivLinearMap g D = D.scalarExtensionLogDeriv g := by
  rw [scalarExtensionLogDerivLinearMap, LinearMap.comp_apply, pointRightLogDerivLinearMap_apply,
    LinearEquiv.coe_toLinearMap, scalarExtensionLogDeriv]

/-- The logarithmic derivative is additive in the derivation. -/
theorem add_scalarExtensionLogDeriv (D' : Derivation R B B) (g : WithConv (H →ₐ[R] B)) :
    (D + D').scalarExtensionLogDeriv g =
      D.scalarExtensionLogDeriv g + D'.scalarExtensionLogDeriv g := by
  simp only [← scalarExtensionLogDerivLinearMap_apply, LinearMap.map_add]

/-- Rescaling the derivation rescales the logarithmic derivative. -/
theorem scalarExtensionLogDeriv_smul (b : B) (g : WithConv (H →ₐ[R] B)) :
    (b • D).scalarExtensionLogDeriv g = b • D.scalarExtensionLogDeriv g := by
  simp only [← scalarExtensionLogDerivLinearMap_apply, LinearMap.map_smul]

/-- The logarithmic derivative along the zero derivation vanishes. -/
@[simp]
theorem zero_scalarExtensionLogDeriv (g : WithConv (H →ₐ[R] B)) :
    (0 : Derivation R B B).scalarExtensionLogDeriv g = 0 := by
  rw [← scalarExtensionLogDerivLinearMap_apply, LinearMap.map_zero]

/-- The identity point has zero logarithmic derivative. -/
@[simp]
theorem scalarExtensionLogDeriv_one : D.scalarExtensionLogDeriv (1 : WithConv (H →ₐ[R] B)) = 0 := by
  rw [scalarExtensionLogDeriv, pointRightLogDeriv_one, map_zero]

/-- **The logarithmic derivative is a crossed homomorphism** for the adjoint action:
`dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem scalarExtensionLogDeriv_mul (g h : WithConv (H →ₐ[R] B)) :
    D.scalarExtensionLogDeriv (g * h) =
      D.scalarExtensionLogDeriv g + Ad g (D.scalarExtensionLogDeriv h) := by
  apply (e).injective
  rw [map_add, tangentScalarExtensionEquiv_adjointLieAut,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv, pointRightLogDeriv_mul]

/-- The logarithmic derivative of an inverse: `dlog g⁻¹ = -Ad g⁻¹ (dlog g)`. -/
theorem scalarExtensionLogDeriv_inv (g : WithConv (H →ₐ[R] B)) :
    D.scalarExtensionLogDeriv g⁻¹ = -Ad g⁻¹ (D.scalarExtensionLogDeriv g) := by
  apply (e).injective
  rw [map_neg, tangentScalarExtensionEquiv_adjointLieAut,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv, pointRightLogDeriv_inv]

/-- **The Maurer–Cartan equation** for the adjoint action of a point on `B ⊗[R] 𝔤`:
`(D ⊗ 𝔤) (Ad g u) = Ad g ((D ⊗ 𝔤) u) + ⁅dlog g, Ad g u⁆`. -/
theorem rTensor_derivation_adjointLieAut (g : WithConv (H →ₐ[R] B)) (u : B ⊗[R] 𝔤) :
    (D : B →ₗ[R] B).rTensor 𝔤 (Ad g u) =
      Ad g ((D : B →ₗ[R] B).rTensor 𝔤 u) + ⁅D.scalarExtensionLogDeriv g, Ad g u⁆ := by
  apply (e).injective
  rw [← Lie.Derivation.ofDerivation_apply, ← Lie.Derivation.ofDerivation_apply,
    tangentScalarExtensionEquiv_ofDerivation, map_add, tangentScalarExtensionEquiv_bracket,
    tangentScalarExtensionEquiv_adjointLieAut, tangentScalarExtensionEquiv_adjointLieAut,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv, tangentScalarExtensionEquiv_ofDerivation,
    tangentDeriv_adDerivation]

/-- **The logarithmic derivative is flat**: for two derivations `D` and `D'` of `B`,
`dlog_⁅D, D'⁆ g = (D ⊗ 𝔤) (dlog_D' g) - (D' ⊗ 𝔤) (dlog_D g) - ⁅dlog_D g, dlog_D' g⁆`. -/
theorem scalarExtensionLogDeriv_lie (D' : Derivation R B B) (g : WithConv (H →ₐ[R] B)) :
    ⁅D, D'⁆.scalarExtensionLogDeriv g =
      (D : B →ₗ[R] B).rTensor 𝔤 (D'.scalarExtensionLogDeriv g) -
        (D' : B →ₗ[R] B).rTensor 𝔤 (D.scalarExtensionLogDeriv g) -
          ⁅D.scalarExtensionLogDeriv g, D'.scalarExtensionLogDeriv g⁆ := by
  apply (e).injective
  rw [← Lie.Derivation.ofDerivation_apply, ← Lie.Derivation.ofDerivation_apply, map_sub, map_sub,
    tangentScalarExtensionEquiv_ofDerivation, tangentScalarExtensionEquiv_ofDerivation,
    tangentScalarExtensionEquiv_bracket]
  simp only [tangentScalarExtensionEquiv_scalarExtensionLogDeriv, pointRightLogDeriv_lie]

/-- **The logarithmic derivative is natural in the group**: the differential of a homomorphism
`φ : H →ₐc[R] K` of coordinate algebras sends `dlog g` to the logarithmic derivative of the image
of `g`. -/
@[simp]
theorem lTensor_dualCotangentMap_scalarExtensionLogDeriv {K : Type*} [CommRing K] [HopfAlgebra R K]
    [Module.Finite R (Bialgebra.CotangentSpace R K)]
    [Module.Projective R (Bialgebra.CotangentSpace R K)] (φ : H →ₐc[R] K)
    (g : WithConv (K →ₐ[R] B)) :
    (dualCotangentMap φ).lTensor B (D.scalarExtensionLogDeriv g) =
      D.scalarExtensionLogDeriv (BialgHom.mapDomain φ g) := by
  apply (e).injective
  rw [tangentScalarExtensionEquiv_lTensor_dualCotangentMap,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv, derivationComp_pointRightLogDeriv]

/-- **Naturality of the logarithmic derivative**: along an algebra map `φ : B → C` intertwining the
derivations `D` of `B` and `D'` of `C`, the logarithmic derivative of the image of `g` is the image
of that of `g`. -/
theorem rTensor_scalarExtensionLogDeriv {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (D' : Derivation R C C) (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B)) :
    φ.toLinearMap.rTensor 𝔤 (D.scalarExtensionLogDeriv g) =
      D'.scalarExtensionLogDeriv (AlgHom.mapValue φ g) := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := C)).injective
  rw [← mapValue_tangentScalarExtensionEquiv, tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_scalarExtensionLogDeriv, mapValue_pointRightLogDeriv D φ D' hφ]

end Derivation
