/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.PseudoReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Determinant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant

/-!
# The adelic modulus on a normal subgroup

Let `K` be a number field, `P` an affine group over `K` and `N` a normal closed subgroup of `P`. An
adelic point `x ∈ P(𝔸_K)` acts on the Lie algebra of `N` by `Ad(x)`, and this file studies the
homomorphism

`δ(x) = ‖det(Ad(x) | Lie N)‖`

to the positive reals, where `‖·‖` is the idele norm. If `P` is a parabolic subgroup of a reductive
group and `N` is its unipotent radical, this is the modulus of `P` in the theory of automorphic
forms.

If `P` is of finite type and `f : P → L` is a quotient homomorphism with kernel `N`, then the
modulus `‖det Ad(x)‖` of `P` (`TauCeti.AdelicPoints.adjointModulus`) is `δ(x)` times the modulus of
`L` at `f(x)`. So `δ` is continuous and trivial on the rational points. For connected `P` with
unipotent radical `N` the quotient `L` is reductive and has trivial modulus, so `δ` is the modulus
of `P`.

## Main definitions

* `TauCeti.HopfIdeal.IsNormal.adjointModulus`: the homomorphism `x ↦ ‖det(Ad(x) | Lie N)‖`.

## Main results

* `TauCeti.HopfIdeal.IsNormal.adelicPoints_adjointModulus_eq_mul`: multiplicativity along `P → L`.
* `TauCeti.HopfIdeal.IsNormal.continuous_adjointModulus`,
  `TauCeti.HopfIdeal.IsNormal.adjointModulus_diagonal`: continuity, and triviality on `P(K)`.
* `TauCeti.HopfIdeal.IsNormal.adjointModulus_eq_adjointModulus_of_reductive`,
  `TauCeti.HopfIdeal.adjointModulus_unipotentRadicalDefiningIdeal_eq_adjointModulus`: it is the
  modulus of `P` if `P ⧸ N` is connected reductive, in particular for the unipotent radical of a
  connected group `P`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 21.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.CommHopfAlgCat
open scoped NNReal

universe u

namespace TauCeti.HopfIdeal

variable {K : Type u} [Field K] [NumberField K]

namespace IsNormal

section Def

variable {H : Type*} [CommRing H] [HopfAlgebra K H] {I : HopfIdeal K H}

/-- The **modulus of an affine group on a normal closed subgroup** `N`: the homomorphism
`x ↦ ‖det(Ad(x) | Lie N)‖` from the adelic points of the group to the positive reals, for the
adjoint action on the Lie algebra of `N` with values in the adele ring and the idele norm. -/
noncomputable def adjointModulus (hI : I.IsNormal) : AdelicPoints (𝓞 K) K H →* ℝ≥0ˣ :=
  ideleNorm.comp (hI.adjointRepresentation (AdeleRing (𝓞 K) K)).detChar

/-- The modulus on a normal closed subgroup `N` is the idele norm of the determinant of the adjoint
action on the Lie algebra of `N`. -/
theorem adjointModulus_eq_ideleNorm_detChar (hI : I.IsNormal) (x : AdelicPoints (𝓞 K) K H) :
    hI.adjointModulus x =
      ideleNorm ((hI.adjointRepresentation (AdeleRing (𝓞 K) K)).detChar x) :=
  (rfl)

end Def

variable {L P : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K P] {I : HopfIdeal K P}

/-- **The modulus is multiplicative along a quotient homomorphism.** Let `P` be an affine group of
finite type over a number field and let `f` be the coordinate map of a quotient homomorphism `P → L`
with kernel `N`. The modulus of `P` at `x` is the modulus on `N` at `x` times the modulus of `L` at
the image of `x`. -/
theorem adelicPoints_adjointModulus_eq_mul (hI : I.IsNormal) (f : L ⟶ P)
    (hf : Function.Injective f.hom) (hker : kernelHopfIdeal f = I) (x : AdelicPoints (𝓞 K) K P) :
    AdelicPoints.adjointModulus K P x =
      hI.adjointModulus x * AdelicPoints.adjointModulus K L (BialgHom.mapDomain f.hom x) := by
  subst hker
  have : Algebra.FiniteType K L := _root_.CommHopfAlgCat.finiteType_of_injective f hf
  rw [AdelicPoints.adjointModulus_eq_ideleNorm_detChar,
    AdelicPoints.adjointModulus_eq_ideleNorm_detChar, adjointModulus_eq_ideleNorm_detChar,
    ← map_mul]
  refine congrArg ideleNorm (Units.ext ?_)
  simpa only [Units.val_mul, Representation.coe_detChar_apply] using
    det_adjointRepresentation_eq_mul f
      (_root_.CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_injective f hf _) x

/-- **The modulus is computed on the kernel of a reductive quotient.** Let `P` be an affine group of
finite type over a number field with a quotient homomorphism onto a connected reductive group, and
let `N` be the kernel. Then the homomorphisms `x ↦ ‖det(Ad(x) | Lie N)‖` and
`x ↦ ‖det(Ad(x) | Lie P)‖` agree. So the former is the modular character of `P(𝔸_K)`, by
`TauCeti.AdelicPoints.modularCharacter_eq_adjointModulus`. -/
theorem adjointModulus_eq_adjointModulus_of_reductive (hI : I.IsNormal)
    {L : FiniteTypeCommHopfAlgCat.{u, u} K} (hL : reductiveCommHopfAlgProperty K L)
    (f : L.obj ⟶ P) (hf : Function.Injective f.hom) (hker : kernelHopfIdeal f = I) :
    hI.adjointModulus = AdelicPoints.adjointModulus K P := by
  ext1 x
  rw [hI.adelicPoints_adjointModulus_eq_mul f hf hker,
    AdelicPoints.adjointModulus_eq_one_of_reductive hL, one_apply, mul_one]

/-- The modulus on a normal closed subgroup is continuous. -/
@[fun_prop]
theorem continuous_adjointModulus (hI : I.IsNormal) : Continuous hI.adjointModulus := by
  -- It is the quotient of the moduli of `P` and of `L = P ⧸ N`.
  let _ := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  have hf := hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants
  have := _root_.CommHopfAlgCat.finiteType_of_injective (coinvariantsι hI) hf
  refine ((AdelicPoints.continuous_adjointModulus K P).div'
    ((AdelicPoints.continuous_adjointModulus K (CommHopfAlgCat.coinvariants hI)).comp
      (BialgHom.continuous_mapDomain (coinvariantsι hI).hom))).congr fun x ↦ ?_
  rw [Pi.div_apply, Function.comp_apply, hI.adelicPoints_adjointModulus_eq_mul (coinvariantsι hI) hf
    (kernelHopfIdeal_coinvariantsι hI), mul_div_cancel_right]

/-- **The modulus on a normal closed subgroup is trivial on rational points.** -/
@[simp]
theorem adjointModulus_diagonal (hI : I.IsNormal) (γ : WithConv (P →ₐ[K] K)) :
    hI.adjointModulus (AdelicPoints.diagonal (𝓞 K) K P γ) = 1 := by
  let _ := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  have h := hI.adelicPoints_adjointModulus_eq_mul (coinvariantsι hI)
    (hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants) (kernelHopfIdeal_coinvariantsι hI)
    (AdelicPoints.diagonal (𝓞 K) K P γ)
  rwa [AdelicPoints.mapDomain_diagonal, AdelicPoints.adjointModulus_diagonal,
    AdelicPoints.adjointModulus_diagonal, mul_one, eq_comm] at h

end IsNormal

/-- **The modulus is computed on the unipotent radical.** For a connected affine group `P` of finite
type over a number field, for instance a parabolic subgroup of a reductive group, with unipotent
radical `N`, the homomorphisms `x ↦ ‖det(Ad(x) | Lie N)‖` and `x ↦ ‖det(Ad(x) | Lie P)‖` agree. -/
theorem adjointModulus_unipotentRadicalDefiningIdeal_eq_adjointModulus
    (P : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hP : geometricallyConnectedCommHopfAlgProperty K P.obj) :
    (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal P).adjointModulus =
      AdelicPoints.adjointModulus K P := by
  have := HopfAlgebra.smooth_of_charZero K P
  have hR := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal P
  exact hR.adjointModulus_eq_adjointModulus_of_reductive
    (FiniteTypeCommHopfAlgCat.reductive_coinvariants_unipotentRadical P hP) (coinvariantsι hR)
    (hopfSubalgebraι_injective hR.isHopfSubalgebra_coinvariants) (kernelHopfIdeal_coinvariantsι hR)

end TauCeti.HopfIdeal
