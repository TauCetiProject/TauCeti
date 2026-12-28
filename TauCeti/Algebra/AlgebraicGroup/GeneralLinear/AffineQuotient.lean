/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Stable.Ideal
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GeometricReductivity
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# The affine quotient by the general linear group in any characteristic

Let `k` be an infinite field and let `GL_n` act on an affine scheme `X = Spec A` over `k`. So `A` is
a commutative comodule algebra over the coordinate ring of `GL_n`, and the coinvariants are the
functions on the affine quotient `X // GL_n`. This file proves that `X → X // GL_n` is surjective,
on prime ideals and, for a finitely generated `A`, on points with values in an algebraically closed
field.

In characteristic zero `GL_n` is linearly reductive, and the result is a case of
`TauCeti.ComoduleAlgebra.comap_surjective_coinvariants`. In positive characteristic `GL_n` is not
linearly reductive for `2 ≤ n`, and `TauCeti.GeneralLinearGroup.comap_map_le_radical` replaces the
Reynolds operator. No finite generation of the coinvariants is necessary.

## Main results

* `TauCeti.GeneralLinear.mem_coinvariants_iff_forall_matrixAction`: the coinvariants are the
  elements that the group `GL_n(k)` fixes.
* `Ideal.comap_map_coinvariants_le_radical`: the contraction of the extension of an
  ideal of the coinvariants is contained in the radical of the ideal.
* `TauCeti.GeneralLinear.comap_surjective_coinvariants`: the quotient map is surjective.
* `TauCeti.GeneralLinear.surjective_comp_val_coinvariants`: the quotient map is surjective on
  algebraically closed points.

## References

* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. 26 (1977), Theorem 3.
-/

public section

open WithConv Matrix TauCeti.ComoduleAlgebra

namespace TauCeti.GeneralLinear

universe u w

variable {k : Type u} [Field k] {n : ℕ} {A : Type w} [CommRing A] [Algebra k A]
  [ComoduleAlgebra k (coordinateHopfAlgebra k n) A]

/-- An invertible matrix acts on a commutative comodule algebra by the algebra homomorphism of the
rational point that it names. -/
private theorem rationalPointAct_generalLinearToPoint_apply {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [ComoduleAlgebra R (coordinateHopfAlgebra R n) A] (g : GL (Fin n) R) (a : A) :
    rationalPointAct R (coordinateHopfAlgebra R n) A (generalLinearToPoint n g) a =
      matrixAction A g a := by
  rw [matrixAction_apply, Comodule.basePointsRepresentation_eq_convolutionAction,
    ← toLinearMap_rationalPointAct, AlgHom.toLinearMap_apply]

/-- Over an infinite field, an element of a comodule algebra over the coordinate ring of `GL_n` is a
coinvariant if and only if each matrix in `GL_n(k)` fixes it. -/
theorem mem_coinvariants_iff_forall_matrixAction [Infinite k] {a : A} :
    a ∈ coinvariants k (coordinateHopfAlgebra k n) A ↔
      ∀ g : GL (Fin n) k, matrixAction A g a = a := by
  simp only [← rationalPointAct_generalLinearToPoint_apply]
  exact mem_coinvariants_iff_forall_rationalPointAct fun _ hx ↦
    eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ (hx g).trans (map_zero _).symm

/-- **Extended ideals and invariants of `GL_n`.** Let `k` be an infinite field of any characteristic
and let `I` be an ideal of the coinvariants of a commutative comodule algebra `A` over the
coordinate ring of `GL_n`. If a coinvariant lies in the ideal of `A` that `I` generates, then a
power of it lies in `I`. -/
theorem _root_.Ideal.comap_map_coinvariants_le_radical [Infinite k]
    (I : Ideal (coinvariants k (coordinateHopfAlgebra k n) A)) :
    (I.map (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A)).comap
      (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A) ≤ I.radical := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain hp' | rfl := CharP.char_is_prime_or_zero k p
  · have : Fact p.Prime := ⟨hp'⟩
    let ρ : GL (Fin n) k →* (A →ₐ[k] A) :=
      (rationalPointAct k (coordinateHopfAlgebra k n) A).comp (pointsMulEquiv n).symm.toMonoidHom
    let : MulSemiringAction (GL (Fin n) k) A :=
      .compHom A ((AlgEquiv.algHomUnitsEquiv k A).toMonoidHom.comp ρ.toHomUnits)
    have hsmul (g : GL (Fin n) k) (a : A) : g • a = matrixAction A g a := by
      -- The action is the restriction along `ρ` of the action of the automorphisms.
      refine (AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply ρ g a).trans ?_
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pointsMulEquiv_symm_apply,
        rationalPointAct_generalLinearToPoint_apply]
    have : SMulCommClass (GL (Fin n) k) k A := ⟨fun g c a ↦ by simp only [hsmul, map_smul]⟩
    have hS : coinvariants k (coordinateHopfAlgebra k n) A =
        FixedPoints.subalgebra k A (GL (Fin n) k) := by
      ext a
      exact mem_coinvariants_iff_forall_matrixAction.trans
        ⟨fun h g ↦ (hsmul g a).trans (h g), fun h g ↦ (hsmul g a).symm.trans (h g)⟩
    have key (S : Subalgebra k A) (hS : S = FixedPoints.subalgebra k A (GL (Fin n) k))
        (I : Ideal S) : (I.map (algebraMap S A)).comap (algebraMap S A) ≤ I.radical := by
      subst hS
      refine TauCeti.GeneralLinearGroup.comap_map_le_radical p (fun a ↦ ?_) I
      simp only [hsmul, ← rationalPointAct_generalLinearToPoint_apply, rationalPointAct_apply]
      exact exists_eval_eq_det_pow_mul_lift _
    exact key _ hS I
  · have := CharP.charP_to_charZero k
    exact (comap_map_coinvariants ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k n)) I).le.trans I.le_radical

/-- **The affine quotient by `GL_n` is surjective**, over an infinite field of any characteristic:
each prime of the coinvariants is the contraction of a prime of `A`. -/
theorem comap_surjective_coinvariants [Infinite k] :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A)) := fun P ↦
  (PrimeSpectrum.mem_range_comap_iff _).2 <| le_antisymm
    ((Ideal.comap_map_coinvariants_le_radical _).trans P.isPrime.radical.le) Ideal.le_comap_map

/-- **The affine quotient by `GL_n` is surjective on algebraically closed points**, over an infinite
field `k` of any characteristic. If `A` is finitely generated, then each point of the coinvariants
with values in an algebraically closed field over `k` extends to a point of `A`. -/
theorem surjective_comp_val_coinvariants [Infinite k] [Algebra.FiniteType k A] {K : Type*}
    [Field K] [IsAlgClosed K] [Algebra k K] :
    Function.Surjective fun ψ : A →ₐ[k] K ↦
      ψ.comp (coinvariants k (coordinateHopfAlgebra k n) A).val :=
  Subalgebra.surjective_comp_val_of_comap_surjective _ comap_surjective_coinvariants

end TauCeti.GeneralLinear
