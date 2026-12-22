/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.NilpotentCone

/-!
# Covectors scaled by a point of the group lie on the coadjoint nilpotent cone

Let `G = Spec H` be an affine group over a commutative ring `R` with Lie algebra `𝔤`, and let `ψ` be
a covector, that is, a point of `𝔤*`, with values in an `R`-algebra `A`. If an `A`-point `g` of `G`
scales `ψ` by `c`, then a homogeneous invariant polynomial function `p` of degree `n` satisfies
`p(ψ) = c ^ n * p(ψ)`. So `p(ψ) = 0` if `c ^ n - 1` is left regular, that is, if multiplication by
`c ^ n - 1` is injective on `A`. If this holds for the degrees of a set of homogeneous generators of
the invariants, then `ψ` lies on the coadjoint nilpotent cone. The argument for a general comodule
is `ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_endOfPoint_eq_mul`.

This is the argument for the nilpotence of the fibres of the singularity stack of the stack of
Langlands parameters. There a covector of the fibre is fixed by
the coadjoint action twisted by the cyclotomic character, and `c` is a power `q ^ m` of the order of
the residue field. The Frobenius element acts through a pinned automorphism of finite order too.
This automorphism disappears in a power of the operator, so the criterion is also stated for an
operator with a power that is the action of a point of `G`.

## Main results

* `TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul`: the criterion for the
  coadjoint nilpotent cone.
* `Module.End.coadjointNilpotentConeIdeal_le_ker_lift_of_pow_eq_endOfPoint`: the criterion for an
  operator with a power that is the action of a point of `G`.
* `TauCeti.eq_zero_of_endOfPoint_eq_mul_of_isCocomm`: for a commutative group the covector is zero
  if `c - 1` is left regular.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.11 and its proof](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

attribute [local instance] Derivation.adjointComodule

section Coadjoint

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **Scaled covectors lie on the coadjoint nilpotent cone.** Suppose that a point `g` of the group
`Spec H` scales the covector `ψ` by `c`. If `c ^ n - 1` is left regular for the degree `n` of each
element of a set of homogeneous generators of the invariant polynomial functions on `𝔤*`, then `ψ`
lies on the coadjoint nilpotent cone. -/
theorem coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul {A : Type*} [CommRing A]
    [Algebra R A] {ψ : 𝔤 →ₗ[R] A} {g : H →ₐ[R] A} {c : A} {s : Set (SymmetricAlgebra R 𝔤)}
    (hg : ∀ x : 𝔤, LinearMap.liftBaseChange A ψ (Comodule.endOfPoint 𝔤 g (1 ⊗ₜ[R] x)) = c * ψ x)
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧
      IsLeftRegular (c ^ n - 1)) :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) := by
  rw [coadjointInvariantPolynomials_def] at hs
  rw [coadjointNilpotentConeIdeal_def, coadjointInvariantPolynomials_def]
  exact ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_endOfPoint_eq_mul
    hg hs hc

/-- **The criterion for an operator with a power in the group.** Let `T` be an operator on `A ⊗ 𝔤`
that scales the covector `ψ` by `c`, and let `T ^ m` be the action of a point `g` of `Spec H`. An
example is the composite of the action of a point and an automorphism of order `m` of the group. If
`c ^ (m * n) - 1` is left regular for the degree `n` of each element of a set of homogeneous
generators of the invariant polynomial functions on `𝔤*`, then `ψ` lies on the coadjoint nilpotent
cone. -/
theorem _root_.Module.End.coadjointNilpotentConeIdeal_le_ker_lift_of_pow_eq_endOfPoint {A : Type*}
    [CommRing A] [Algebra R A] {ψ : 𝔤 →ₗ[R] A} {g : H →ₐ[R] A} {c : A}
    {s : Set (SymmetricAlgebra R 𝔤)}
    (T : Module.End A (A ⊗[R] 𝔤)) (hT : LinearMap.liftBaseChange A ψ ∘ₗ T =
      c • LinearMap.liftBaseChange A ψ) {m : ℕ} (hm : T ^ m = Comodule.endOfPoint 𝔤 g)
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧
      IsLeftRegular (c ^ (m * n) - 1)) :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) := by
  -- The covector intertwines `T` with multiplication by `c`, so it intertwines the powers.
  have h := Module.End.commute_pow_left_of_commute (f := LinearMap.liftBaseChange A ψ) (g := T)
    (g₂ := c • (1 : Module.End A A)) (by rw [hT, LinearMap.smul_comp, Module.End.one_eq_id,
      LinearMap.id_comp]) m
  refine coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul (g := g) (c := c ^ m)
    (fun x ↦ ?_) hs fun p hp ↦ ?_
  · rw [← hm, ← LinearMap.comp_apply, ← h]
    simp [smul_pow]
  · simpa only [pow_mul] using hc p hp

/-- **The case of a commutative group.** If the group is commutative, its coadjoint action is
trivial. So a covector that a point of the group scales by `c` is zero if `c - 1` is left regular.
For the multiplicative group and `c = q`, this holds if multiplication by `q - 1` is injective on
`A`. -/
theorem eq_zero_of_endOfPoint_eq_mul_of_isCocomm [Coalgebra.IsCocomm R H] {A : Type*} [CommRing A]
    [Algebra R A] {ψ : 𝔤 →ₗ[R] A} {g : H →ₐ[R] A} {c : A}
    (hg : ∀ x : 𝔤, LinearMap.liftBaseChange A ψ (Comodule.endOfPoint 𝔤 g (1 ⊗ₜ[R] x)) = c * ψ x)
    (hc : IsLeftRegular (c - 1)) : ψ = 0 := by
  ext x
  have h := hg x
  rw [g.adjointComodule_endOfPoint_eq_self_of_isCocomm, LinearMap.liftBaseChange_tmul,
    one_smul] at h
  exact hc.mul_left_eq_zero_iff.mp (by rw [sub_mul, ← h, one_mul, sub_self])

end Coadjoint

end TauCeti
