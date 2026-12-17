/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ContravariantDual
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Transpose
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ContravariantDual
import TauCeti.Algebra.Coalgebra.Subcomodule.Dual
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# The contravariant dual of a representation of `GLₙ`

Let `M` be a finite projective representation of `GLₙ` over a commutative ring `R`, that is, a
finite projective comodule over the coordinate Hopf algebra. Its *contravariant dual* is the dual
module `Hom(M, R)` with the action

```text
(g · φ)(m) = φ(gᵀ m).
```

It is the contravariant dual `TauCeti.Comodule.contravariantDual` for the transpose
anti-involution `τ(g) = gᵀ` of `GLₙ`, whose coordinate map is
`TauCeti.GeneralLinear.transposeCoordinateAlgEquiv`. As the transpose fixes the diagonal torus
pointwise, the contravariant dual has the same weights as `M`, and over a field the same weight
multiplicities, whereas the weights of the ordinary dual `(g · φ)(m) = φ(g⁻¹ m)` are the inverses
of the weights of `M`. As the transpose is an involution, evaluation identifies `M` with its
double contravariant dual.

The standard representation `Rⁿ` is its own contravariant dual: the dot product satisfies
`⟨g v, w⟩ = ⟨v, gᵀ w⟩`, so `v ↦ ⟨v, ·⟩` is an isomorphism of representations from `Rⁿ` to its
contravariant dual.

## Main declarations

* `TauCeti.GeneralLinear.contravariantDual`: the contravariant dual of a representation of `GLₙ`
  with respect to the transpose, an explicit and non-global comodule structure.
* `TauCeti.GeneralLinear.contravariantDualEval`: evaluation, as a morphism from a representation
  to its double contravariant dual.
* `TauCeti.GeneralLinear.standardComoduleToContravariantDual`: the dot product, as a morphism
  from the standard representation to its contravariant dual.

## Main results

* `TauCeti.GeneralLinear.dualTensorHom_contravariantDual_coact_apply`: the coaction of the
  contravariant dual is characterized by `Σ φ₀(m) φ₁ = τ(c(φ, m))`, where `c(φ, m)` is the matrix
  coefficient.
* `TauCeti.GeneralLinear.baseChangeEvaluation_contravariantDual_endOfPoint`: a point `g` acts on
  the contravariant dual by the adjoint of the action of `gᵀ`.
* `TauCeti.GeneralLinear.mem_weightSpace_diagonalTorus_contravariantDual_iff`: a functional has
  weight `x` for the diagonal torus in the contravariant dual if and only if it vanishes on the
  weight spaces of `M` of all other weights.
* `TauCeti.GeneralLinear.finrank_weightSpace_diagonalTorus_contravariantDual`: over a field, a
  representation and its contravariant dual have the same weight multiplicities.
* `TauCeti.GeneralLinear.isSimpleOrder_contravariantDual_iff`: over a field, the contravariant
  dual of a finite-dimensional representation of `GLₙ` is simple if and only if the
  representation is.
* `TauCeti.GeneralLinear.contravariantDualEval_bijective`: biduality.
* `TauCeti.GeneralLinear.standardComoduleToContravariantDual_bijective`: the standard
  representation is isomorphic to its contravariant dual.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.16 and
  2.12-2.13.
-/

public section

open WithConv TauCeti.DiagonalizableGroup
open scoped Matrix TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

section Dual

variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  [Module.Finite R M] [Module.Projective R M]

/-- **The contravariant dual of a representation of `GLₙ`**, with respect to the transpose: the
dual module with the action `(g · φ)(m) = φ(gᵀ m)`. It is the dual comodule corestricted along the
coordinate map of inverse transpose, and it is deliberately not a global instance, as
`Module.Dual R M` carries several coactions. -/
@[instance_reducible]
noncomputable def contravariantDual : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) :=
  Comodule.contravariantDual M (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom

variable {M}

/-- The contravariant dual of a representation of `GLₙ` is the contravariant dual comodule with
respect to the coordinate map of inverse transpose. -/
theorem contravariantDual_def :
    contravariantDual (n := n) M =
      Comodule.contravariantDual M (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom :=
  (rfl)

/-- Characteristic equation for the coaction of the contravariant dual of a representation of
`GLₙ`: `Σ φ₀(m) φ₁ = τ(c(φ, m))`, where `c(φ, m)` is the matrix coefficient and `τ` the
coordinate map of the transpose. -/
theorem dualTensorHom_contravariantDual_coact_apply (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M (coordinateHopfAlgebra R n) ((contravariantDual (n := n) M).coact φ) m =
      transposeCoordinateAlgEquiv R n
        (Comodule.matrixCoefficient (R := R) (C := coordinateHopfAlgebra R n) φ m) := by
  rw [transposeCoordinateAlgEquiv_apply]
  exact Comodule.dualTensorHom_contravariantDual_coact_apply _ φ m

/-- In the dual basis of a basis `b` of a finite free representation of `GLₙ`, the coefficient
matrix of the contravariant dual is the transpose of the coefficient matrix of `b` with the
coordinate map of the transpose applied to every entry. -/
theorem coefficientMatrix_contravariantDual_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι R M) :
    (letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := contravariantDual M
     Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b.dualBasis) =
      ((Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) b).map
        (transposeCoordinateAlgEquiv R n))ᵀ := by
  refine (Comodule.coefficientMatrix_contravariantDual_dualBasis _ b).trans ?_
  simp only [BialgHom.coe_toCoalgHom, ← transposeCoordinateAlgEquiv_apply]

/-- **The action of a point of `GLₙ` on the contravariant dual.** Acting by a point `g` on the
contravariant dual is adjoint, under the scalar-extended evaluation pairing, to acting on `M` by
the point `g ∘ τ`, whose matrix is the transpose of the matrix of `g`
(`TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_transposeCoordinateAlgEquiv`): this is the
formula `(g · φ)(m) = φ(gᵀ m)`. -/
theorem baseChangeEvaluation_contravariantDual_endOfPoint {A : Type*} [CommSemiring A]
    [Algebra R A] (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (ξ : A ⊗[R] Module.Dual R M)
    (z : A ⊗[R] M) :
    (letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := contravariantDual M
     TauCeti.Module.Dual.baseChangeEvaluation (R := R) (M := M) (A := A)
        (Comodule.endOfPoint (Module.Dual R M) g.ofConv ξ) z) =
      TauCeti.Module.Dual.baseChangeEvaluation (R := R) (M := M) (A := A) ξ
        (Comodule.endOfPoint M (g.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)) z) := by
  rw [← ofConv_toConv (g.ofConv.comp
    (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)),
    toConv_comp_transposeCoordinateAlgEquiv_eq_inv]
  exact Comodule.baseChangeEvaluation_contravariantDual_endOfPoint
    (inverseTransposeCoordinateIso R n).hom.hom g ξ z

/-! ### Weights for the diagonal torus -/

/-- The transpose fixes the diagonal torus, in the form used by the weight theory of contravariant
duals: the coordinate map of the diagonal torus is unchanged by precomposition with the antipode
followed by the coordinate map of inverse transpose. This is the hypothesis of the results of
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ContravariantDual`, for instance of
`TauCeti.DiagonalizableGroup.weightSpaceContravariantDualEquiv`, which identifies each weight
space of the contravariant dual with the dual of the weight space of the same weight. -/
theorem diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode
    (a : coordinateHopfAlgebra R n) :
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom
        ((inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom (HopfAlgebra.antipode R a)) =
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom a := by
  rw [BialgHom.coe_toCoalgHom, BialgHom.coe_toCoalgHom, ← transposeCoordinateAlgEquiv_apply,
    diagonalTorusCoordinateMap_transposeCoordinateAlgEquiv]

/-- **The contravariant dual of a representation of `GLₙ` has the same weights.** A functional has
weight `x` for the diagonal torus in the contravariant dual of `M` if and only if it vanishes on
every vector of `M` whose weight is different from `x`. -/
theorem mem_weightSpace_diagonalTorus_contravariantDual_iff
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    {φ : Module.Dual R M} :
    (letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := contravariantDual M
     φ ∈ weightSpace (Module.Dual R M)
        (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x) ↔
      ∀ y, y ≠ x → ∀ v ∈ weightSpace M
        (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom y, φ v = 0 :=
  DiagonalizableGroup.mem_weightSpace_contravariantDual_iff _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode

/-! ### Biduality -/

/-- The transpose is an involution of `GLₙ`, in the form used by biduality and by the transpose
of a pairing: the antipode followed by the coordinate map of inverse transpose is an involution
of the coordinate Hopf algebra. This is the hypothesis of
`TauCeti.Comodule.contravariantDualEval` and of `TauCeti.Comodule.Hom.contravariantDualFlip`. -/
theorem inverseTransposeCoordinateIso_hom_antipode_apply_apply (a : coordinateHopfAlgebra R n) :
    (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom (HopfAlgebra.antipode R
      ((inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom (HopfAlgebra.antipode R a))) = a := by
  simp only [BialgHom.coe_toCoalgHom, ← transposeCoordinateAlgEquiv_apply,
    transposeCoordinateAlgEquiv_apply_apply]

/-- **Biduality for the contravariant dual of a representation of `GLₙ`.** As the transpose is an
involution, evaluation is a morphism of comodules from `M` to its double contravariant dual. -/
noncomputable def contravariantDualEval :
    letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R M) := contravariantDual M
    letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R (Module.Dual R M)) :=
      contravariantDual (Module.Dual R M)
    Comodule.Hom R (coordinateHopfAlgebra R n) M (Module.Dual R (Module.Dual R M)) :=
  Comodule.contravariantDualEval (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom
    inverseTransposeCoordinateIso_hom_antipode_apply_apply

/-- The biduality morphism of the contravariant dual of a representation of `GLₙ` is
evaluation. -/
@[simp]
theorem contravariantDualEval_apply (m : M) (φ : Module.Dual R M) :
    contravariantDualEval (n := n) m φ = φ m :=
  Comodule.contravariantDualEval_apply _ _ m φ

/-- The biduality morphism of the contravariant dual of a representation of `GLₙ` is bijective. -/
theorem contravariantDualEval_bijective :
    Function.Bijective (contravariantDualEval (R := R) (n := n) (M := M)) :=
  Comodule.contravariantDualEval_bijective _ _

end Dual

section Field

variable {k : Type u} [Field k]
variable {M : Type*} [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]
  [FiniteDimensional k M]

/-- **The contravariant dual of a representation of `GLₙ` has the same weight multiplicities.**
Over a field, the weight spaces for the diagonal torus of a finite-dimensional representation of
`GLₙ` and of its contravariant dual have the same dimension. -/
theorem finrank_weightSpace_diagonalTorus_contravariantDual
    (x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    (letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k M) := contravariantDual M
     Module.finrank k (weightSpace (Module.Dual k M)
        (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x)) =
      Module.finrank k (weightSpace M
        (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x) :=
  DiagonalizableGroup.finrank_weightSpace_contravariantDual _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode x

end Field

/-! ### Simplicity -/

/-- **Contravariant duality of representations of `GLₙ` preserves simplicity.** The contravariant
dual of a finite-dimensional representation `M` of `GLₙ` over a field is simple if and only if
`M` is simple. -/
theorem isSimpleOrder_contravariantDual_iff (k : Type u) [Field k] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]
    [FiniteDimensional k M] :
    (letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k M) := contravariantDual M
     IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (Module.Dual k M))) ↔
      IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) M) := by
  rw [contravariantDual_def]
  exact Subcomodule.isSimpleOrder_contravariantDual_iff
    (Function.Involutive.injective fun a ↦ HopfAlgebra.antipode_antipode a)
    (Function.Involutive.injective inverseTransposeCoordinateIso_hom_hom_apply_apply)

/-! ### The standard representation -/

section Standard

attribute [local instance] standardComodule

variable (R n)

/-- **The standard representation of `GLₙ` is its own contravariant dual.** The dot product
`v ↦ ⟨v, ·⟩` is a morphism of comodules from the standard representation `Rⁿ` to its
contravariant dual: `⟨g v, w⟩ = ⟨v, gᵀ w⟩`. -/
noncomputable def standardComoduleToContravariantDual :
    letI : Comodule R (coordinateHopfAlgebra R n) (Module.Dual R (Fin n → R)) :=
      contravariantDual (Fin n → R)
    Comodule.Hom R (coordinateHopfAlgebra R n) (Fin n → R) (Module.Dual R (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).toContravariantDual
    (inverseTransposeCoordinateIso R n).hom.hom.toCoalgHom <| by
    simp only [BialgHom.coe_toCoalgHom, ← transposeCoordinateAlgEquiv_apply]
    rw [coefficientMatrix_basisFun, map_transposeCoordinateAlgEquiv_genericMatrix]

variable {R n}

/-- The morphism from the standard representation of `GLₙ` to its contravariant dual is the dot
product. -/
@[simp]
theorem standardComoduleToContravariantDual_apply (v w : Fin n → R) :
    standardComoduleToContravariantDual R n v w = v ⬝ᵥ w := by
  rw [standardComoduleToContravariantDual, Module.Basis.toContravariantDual_apply,
    Module.Basis.toDual_apply_eq_sum]
  simp only [Pi.basisFun_repr, dotProduct]

variable (R n) in
/-- **The standard representation of `GLₙ` is isomorphic to its contravariant dual**: the
morphism given by the dot product is bijective. -/
theorem standardComoduleToContravariantDual_bijective :
    Function.Bijective (standardComoduleToContravariantDual R n) :=
  Module.Basis.toContravariantDual_bijective _ _ _

end Standard

end TauCeti.GeneralLinear
