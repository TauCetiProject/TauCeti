/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Exponential
import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.RepresentationTheory.Lie.AdNilpotent

/-!
# The Weyl point of an `sl₂`-triple

Let `G = Spec H` be an affine monoid over a field `k` of characteristic zero, for example an affine
group, and let `(h, e, f)` be an `sl₂`-triple in the Lie algebra of `G`. The elements `e` and `f`
are nilpotent, so they have exponentials in `G(k)`. The rational point `n = exp(e) exp(-f) exp(e)`
of `G` is the image of the matrix `!![0, 1; -1, 0]` under the homomorphism `SL₂ → G` with
differential given by the triple. This file defines `n` directly by the exponentials.

On a finite-dimensional representation `n` acts by the product of the three exponentials of
operators. In the adjoint representation this gives the reflection `y ↦ y - c • h` on the elements
`y` with `⁅y, e⁆ = c • e` and `⁅y, f⁆ = -(c • f)`.

Let `D(X) → G` be a homomorphism from a torus. Suppose that `h` is the tangent vector of an additive
map `β : X → ℤ`, and that `e` and `f` belong to the weight spaces of `α` and `-α`. Then `n` acts on
`D(X)` through the map `χ ↦ χ - β χ • α` of the characters. For a split maximal torus of a reductive
group, a root `α` and its coroot `β` this is the reflection in the Weyl group. It is not enough that
`h` is a coroot, because `e` and `f` need not be root vectors for the torus.

## Main definitions

* `IsSl2Triple.weylPoint`: the rational point `exp(e) exp(-f) exp(e)`.

## Main results

* `IsSl2Triple.weylPoint_def`: the formula for the Weyl point.
* `IsSl2Triple.mapDomain_weylPoint`: a homomorphism carries the Weyl point of a triple to that of
  its image.
* `IsSl2Triple.basePointsRepresentation_weylPoint`: the operator of the Weyl point in a
  finite-dimensional representation.
* `IsSl2Triple.basePointsRepresentation_adjoint_weylPoint`: the Weyl point acts as a reflection in
  the adjoint representation.
* `IsSl2Triple.conjugatesBy_weylPoint`: the Weyl point acts on a torus as a reflection of the
  characters, if `h` is a coroot and `e` and `f` are root vectors.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §6.4 and §7.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 20.
-/

public section

open TauCeti TauCeti.Bialgebra WithConv

namespace IsSl2Triple

universe u v

section Bialgebra

variable {k : Type u} {H : Type v} [Field k] [CharZero k] [CommRing H] [_root_.Bialgebra k H]
  {h e f : Derivation k H (CounitAlgebra k H k)}

/-- **The Weyl point of an `sl₂`-triple** `(h, e, f)` in the Lie algebra of an affine monoid over a
field of characteristic zero: the rational point `exp(e) exp(-f) exp(e)`. -/
noncomputable def weylPoint (t : IsSl2Triple h e f) : WithConv (H →ₐ[k] k) :=
  letI : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  toConv (expPoint e t.exists_iterate_leftInvariantDerivation_e_eq_zero) *
    toConv (expPoint (-f) t.neg_symm.exists_iterate_leftInvariantDerivation_e_eq_zero) *
      toConv (expPoint e t.exists_iterate_leftInvariantDerivation_e_eq_zero)

/-- The Weyl point of a triple is the product of the exponential points of `e`, `-f` and `e`. -/
theorem weylPoint_def (t : IsSl2Triple h e f) :
    letI : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
    t.weylPoint =
      toConv (expPoint e t.exists_iterate_leftInvariantDerivation_e_eq_zero) *
        toConv (expPoint (-f) t.neg_symm.exists_iterate_leftInvariantDerivation_e_eq_zero) *
          toConv (expPoint e t.exists_iterate_leftInvariantDerivation_e_eq_zero) :=
  (rfl)

/-- **Naturality of the Weyl point.** A homomorphism of monoids whose differential carries the
raising and the lowering element of one triple to those of another carries the Weyl point of the
first triple to that of the second. -/
theorem mapDomain_weylPoint {H' : Type*} [CommRing H'] [_root_.Bialgebra k H']
    (t : IsSl2Triple h e f) (φ : H' →ₐc[k] H) {h' e' f' : Derivation k H' (CounitAlgebra k H' k)}
    (t' : IsSl2Triple h' e' f') (he : derivationComp φ e = e') (hf : derivationComp φ f = f') :
    φ.mapDomain t.weylPoint = t'.weylPoint := by
  subst he hf
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  let : Algebra ℚ H' := Algebra.compHom H' (algebraMap ℚ k)
  have h₁ := φ.mapDomain_toConv_expPoint e t.exists_iterate_leftInvariantDerivation_e_eq_zero
    t'.exists_iterate_leftInvariantDerivation_e_eq_zero
  have h₂ := φ.mapDomain_toConv_expPoint (-f)
    t.neg_symm.exists_iterate_leftInvariantDerivation_e_eq_zero
    (by rw [map_neg]; exact t'.neg_symm.exists_iterate_leftInvariantDerivation_e_eq_zero)
  rw [weylPoint_def, weylPoint_def, map_mul, map_mul, h₁, h₂]
  simp only [map_neg]

end Bialgebra

section HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

open Comodule in
/-- On a finite-dimensional representation the Weyl point of a triple acts by the product of the
exponentials of the operators of `e`, `-f` and `e`. -/
theorem basePointsRepresentation_weylPoint {M : Type*} [AddCommGroup M] [Module k M] [Module ℚ M]
    [FiniteDimensional k M] [Comodule k H M] {h e f : Derivation k H (CounitAlgebra k H k)}
    (t : IsSl2Triple h e f) :
    Comodule.basePointsRepresentation (H := H) M t.weylPoint =
      IsNilpotent.exp (Comodule.differential (R := k) (H := H) (M := M) e) *
        IsNilpotent.exp (-Comodule.differential (R := k) (H := H) (M := M) f) *
          IsNilpotent.exp (Comodule.differential (R := k) (H := H) (M := M) e) := by
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  have h₁ {d : Derivation k H (CounitAlgebra k H k)}
      (hd : ∀ a, ∃ n, (leftInvariantDerivation d)^[n] a = 0) :=
    Comodule.basePointsRepresentation_expPoint (M := M) hd <|
      isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
        hd
  rw [weylPoint_def, map_mul, map_mul, h₁, h₁, map_neg]

attribute [local instance] Derivation.adjointComodule in
/-- **The Weyl point acts as a reflection in the adjoint representation.** If `y` has weight `c` on
`e` and weight `-c` on `f`, then the Weyl point of `(h, e, f)` carries `y` to `y - c • h`. The
triple is given in the model of the Lie algebra by linear forms on the cotangent space. -/
theorem basePointsRepresentation_adjoint_weylPoint [Module.Finite k (CotangentSpace k H)]
    {h e f y : Module.Dual k (CotangentSpace k H)} (t : IsSl2Triple h e f) {c : k}
    (hye : ⁅y, e⁆ = c • e) (hyf : ⁅y, f⁆ = -(c • f)) :
    Comodule.basePointsRepresentation (H := H) (Module.Dual k (CotangentSpace k H))
      (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).weylPoint y =
        y - c • h := by
  let _ : LieAlgebra ℚ (Module.Dual k (CotangentSpace k H)) := ratLieAlgebra k _
  have he : IsNilpotent (LieAlgebra.ad k (Module.Dual k (CotangentSpace k H)) e) :=
    isNilpotent_apply_of_lie_eq_smul (ρ := LieAlgebra.ad k _) (two_ne_zero (α := k))
      (t.lie_h_e_smul k)
  have hf : IsNilpotent (LieAlgebra.ad k (Module.Dual k (CotangentSpace k H)) f) :=
    isNilpotent_apply_of_lie_eq_smul (ρ := LieAlgebra.ad k _) (two_ne_zero (α := k))
      (t.symm.lie_h_e_smul k)
  rw [← weylAut_apply_of_lie_eq_smul he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero t
    hye hyf, weylAut_apply, expAd_apply _ he, expAd_apply _ (by simpa using hf.neg),
    expAd_apply _ he, basePointsRepresentation_weylPoint]
  simp only [Derivation.cotangentDualLieEquiv_apply,
    differential_adjointComodule_cotangentLinearEquiv, map_neg, mul_apply_eq_comp]
  -- The two sides use different `ℚ`-module structures, and such a structure is unique.
  congr! <;> exact Subsingleton.elim _ _

open BialgHom in
/-- **The Weyl point acts on a torus as a reflection.** Let `D(X) → G` be a homomorphism from a
torus with coordinate map `π`. If `h` is the tangent vector of an additive map `β : X → ℤ`, and `e`
and `f` belong to the weight spaces of `α` and `-α`, then the Weyl point of `(h, e, f)` acts on
`D(X)` through the map `χ ↦ χ - β χ • α` of the characters. -/
theorem conjugatesBy_weylPoint {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Module.Finite k (CotangentSpace k H)] {X : Type*} [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)} {α : X} {β : X →ₗ[ℤ] ℤ}
    {h e f : Module.Dual k (CotangentSpace k H)} (t : IsSl2Triple h e f)
    (hh : h = tangentVector π (Algebra.linearMap ℤ k ∘ₗ β))
    (he : e ∈ Derivation.adjointWeightSpace π (.ofAdd α))
    (hf : f ∈ Derivation.adjointWeightSpace π (.ofAdd (-α))) :
    π.ConjugatesBy (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).weylPoint
      (Module.preReflection α β).toAddMonoidHom.toMultiplicative := by
  refine conjugatesBy_iff_basePointsRepresentation_tangentVector.mpr fun c ↦ ?_
  rw [t.basePointsRepresentation_adjoint_weylPoint (lie_tangentVector π c he)
    (by rw [lie_tangentVector π c hf, map_neg, neg_smul]), hh, ← map_smul, ← map_sub]
  refine congrArg _ (LinearMap.ext fun χ ↦ ?_)
  simp [Module.preReflection_apply, mul_comm]

end HopfAlgebra

end IsSl2Triple
