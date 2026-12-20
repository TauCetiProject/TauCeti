/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CoadjointNilpotentCone

/-!
# Covectors scaled by a point of the group lie on the coadjoint nilpotent cone

Let `G = Spec H` be an affine group over a commutative ring `R` that acts on the dual `M*` of a
module `M`, and let `ψ` be a point of `M*` with values in an `R`-algebra `A`. If an `A`-point `g` of
`G` scales `ψ` by `c`, then an invariant polynomial function `p` of degree `n` satisfies
`p(ψ) = c ^ n * p(ψ)`. So `p(ψ) = 0` if `c ^ n - 1` is a unit. If this holds for the degrees of a
set of homogeneous generators of the invariants, then `ψ` lies on the zero fibre of the quotient map
`M* → M* // G`.

For the coadjoint representation, this is the argument for the nilpotence of the fibres of the
singularity stack of the stack of Langlands parameters. There a covector of the fibre is fixed by
the coadjoint action twisted by the cyclotomic character, and `c` is a power `q ^ m` of the order of
the residue field. The Frobenius element acts through a pinned automorphism of finite order too.
This automorphism disappears in a power of the operator, so the criterion is also stated for an
operator with a power that is the action of a point of `G`.

## Main results

* `TauCeti.ComoduleAlgebra.lift_eq_zero_of_endOfPoint_eq_mul`: a homogeneous invariant of degree `n`
  vanishes at `ψ` if `c ^ n - 1` is a unit.
* `TauCeti.ComoduleAlgebra.symmetricAlgebraHilbertIdeal_le_ker_lift_of_endOfPoint_eq_mul`: the
  criterion for the zero fibre.
* `TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul`: the criterion for the
  coadjoint nilpotent cone.
* `TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_of_pow_eq_endOfPoint`: the criterion for an
  operator with a power that is the action of a point of `G`.
* `TauCeti.eq_zero_of_endOfPoint_eq_mul_of_isCocomm`: for a commutative group the covector is zero.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.11 and its proof](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct

namespace TauCeti

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

namespace ComoduleAlgebra

variable {R H M A : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup M] [Module R M]
  [Comodule R H M] [CommRing A] [Algebra R A] {ψ : M →ₗ[R] A} {g : H →ₐ[R] A} {c : A}

/-- **Homogeneous invariants vanish at a scaled point.** If a point `g` of `Spec H` scales the point
`ψ` by `c`, then a homogeneous invariant of degree `n` vanishes at `ψ` if `c ^ n - 1` is a unit. -/
theorem lift_eq_zero_of_endOfPoint_eq_mul
    (hg : ∀ x : M, LinearMap.liftBaseChange A ψ (Comodule.endOfPoint M g (1 ⊗ₜ[R] x)) = c * ψ x)
    {n : ℕ} (hn : IsUnit (c ^ n - 1)) {p : SymmetricAlgebra R M}
    (hp : p ∈ coinvariants R H (SymmetricAlgebra R M))
    (hpn : p ∈ SymmetricAlgebra.homogeneousSubmodule R M n) :
    SymmetricAlgebra.lift ψ p = 0 := by
  have h := lift_liftBaseChange_endOfPoint_of_mem_coinvariants hp g ψ
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq (SymmetricAlgebra.lift ψ) _ c
    (fun x ↦ by simpa using hg x) hpn] at h
  exact hn.mul_right_eq_zero.mp (by rw [sub_mul, h, one_mul, sub_self])

/-- **Scaled points lie on the zero fibre.** Suppose that a point `g` of `Spec H` scales the point
`ψ` by `c`. If `c ^ n - 1` is a unit for the degree `n` of each element of a set of homogeneous
generators of the invariants, then `ψ` lies on the zero fibre of the quotient map. -/
theorem symmetricAlgebraHilbertIdeal_le_ker_lift_of_endOfPoint_eq_mul
    (hg : ∀ x : M, LinearMap.liftBaseChange A ψ (Comodule.endOfPoint M g (1 ⊗ₜ[R] x)) = c * ψ x)
    {s : Set (SymmetricAlgebra R M)}
    (hs : Algebra.adjoin R s = coinvariants R H (SymmetricAlgebra R M))
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R M n ∧ IsUnit (c ^ n - 1)) :
    (coinvariants R H (SymmetricAlgebra R M)).symmetricAlgebraHilbertIdeal ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : SymmetricAlgebra R M →+* A) := by
  refine Subalgebra.symmetricAlgebraHilbertIdeal_le_iff.mpr fun p hp hp₀ ↦ ?_
  -- On the invariants, the value at `ψ` is the value at the origin, since this holds on `s`.
  have h : SymmetricAlgebra.lift ψ p =
      (Algebra.ofId R A).comp SymmetricAlgebra.algebraMapInv p := by
    refine AlgHom.eqOn_adjoin_iff.mpr (fun x hx ↦ ?_) (hs ▸ hp)
    obtain ⟨n, hxn, hn⟩ := hc x hx
    rw [lift_eq_zero_of_endOfPoint_eq_mul hg hn (hs ▸ Algebra.subset_adjoin hx) hxn]
    rcases n.eq_zero_or_pos with rfl | hpos
    · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hn)
      exact Subsingleton.elim _ _
    · rw [AlgHom.comp_apply, SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp
        (HomogeneousIdeal.mem_irrelevant_of_mem _ hpos hxn), map_zero]
  rw [RingHom.mem_ker, RingHom.coe_coe, h, AlgHom.comp_apply, hp₀, map_zero]

end ComoduleAlgebra

universe u v

attribute [local instance] Derivation.adjointComodule

section Coadjoint

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **Scaled covectors lie on the coadjoint nilpotent cone.** Suppose that a point `g` of the group
`Spec H` scales the covector `ψ` by `c`. If `c ^ n - 1` is a unit for the degree `n` of each element
of a set of homogeneous generators of the invariant polynomial functions on `𝔤*`, then `ψ` lies on
the coadjoint nilpotent cone. -/
theorem coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul {A : Type*} [CommRing A]
    [Algebra R A] {ψ : 𝔤 →ₗ[R] A} {g : H →ₐ[R] A} {c : A} {s : Set (SymmetricAlgebra R 𝔤)}
    (hg : ∀ x : 𝔤, LinearMap.liftBaseChange A ψ (Comodule.endOfPoint 𝔤 g (1 ⊗ₜ[R] x)) = c * ψ x)
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧ IsUnit (c ^ n - 1)) :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) := by
  rw [coadjointInvariantPolynomials_def] at hs
  rw [coadjointNilpotentConeIdeal_def, coadjointInvariantPolynomials_def]
  exact ComoduleAlgebra.symmetricAlgebraHilbertIdeal_le_ker_lift_of_endOfPoint_eq_mul hg hs hc

/-- **The criterion for an operator with a power in the group.** Let `T` be an operator on `A ⊗ 𝔤`
that scales the covector `ψ` by `c`, and let `T ^ m` be the action of a point `g` of `Spec H`. An
example is the composite of the action of a point and an automorphism of order `m` of the group. If
`c ^ (m * n) - 1` is a unit for the degree `n` of each element of a set of homogeneous generators of
the invariant polynomial functions on `𝔤*`, then `ψ` lies on the coadjoint nilpotent cone. -/
theorem coadjointNilpotentConeIdeal_le_ker_lift_of_pow_eq_endOfPoint {A : Type*} [CommRing A]
    [Algebra R A] {ψ : 𝔤 →ₗ[R] A} {g : H →ₐ[R] A} {c : A} {s : Set (SymmetricAlgebra R 𝔤)}
    (T : Module.End A (A ⊗[R] 𝔤)) (hT : LinearMap.liftBaseChange A ψ ∘ₗ T =
      c • LinearMap.liftBaseChange A ψ) {m : ℕ} (hm : T ^ m = Comodule.endOfPoint 𝔤 g)
    (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧
      IsUnit (c ^ (m * n) - 1)) :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) := by
  have h (m : ℕ) : LinearMap.liftBaseChange A ψ ∘ₗ (T ^ m) =
      c ^ m • LinearMap.liftBaseChange A ψ := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_eq_id, LinearMap.comp_id]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hT, LinearMap.smul_comp, ih,
        smul_smul, pow_succ']
  refine coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul (g := g) (c := c ^ m)
    (fun x ↦ ?_) hs fun p hp ↦ ?_
  · rw [← hm, ← LinearMap.comp_apply, h]
    simp
  · simpa only [pow_mul] using hc p hp

end Coadjoint

/-- **The case of a commutative group.** If the group is commutative, its coadjoint action is
trivial. So a covector that a point of the group scales by `c` is zero if `c - 1` is a unit. For the
multiplicative group and `c = q`, this is the case in which `q - 1` is invertible. -/
theorem eq_zero_of_endOfPoint_eq_mul_of_isCocomm {k : Type u} [Field k] (H : CommHopfAlgCat.{u} k)
    [Module.Finite k (Bialgebra.CotangentSpace k H)] [Coalgebra.IsCocomm k H] {A : Type*}
    [CommRing A] [Algebra k A] {ψ : Module.Dual k (Bialgebra.CotangentSpace k H) →ₗ[k] A}
    {g : H →ₐ[k] A} {c : A} (hg : ∀ x, LinearMap.liftBaseChange A ψ
      (Comodule.endOfPoint (Module.Dual k (Bialgebra.CotangentSpace k H)) g (1 ⊗ₜ[k] x)) = c * ψ x)
    (hc : IsUnit (c - 1)) : ψ = 0 := by
  ext x
  have h := hg x
  rw [Comodule.endOfPoint_one_tmul, CommHopfAlgCat.coact_adjointComodule_eq_tmul_one_of_isCocomm H]
    at h
  refine hc.mul_right_eq_zero.mp ?_
  rw [sub_mul, ← h]
  simp

end TauCeti
