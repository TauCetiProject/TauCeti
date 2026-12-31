/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimesInProgressions
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.Representative

/-!
# Multiplication matrices of prime elements are Frobenius elements

Let `K` be a number field with a ring isomorphism `e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b`, and let
`N ≥ 1`. A level-`N` multiplication matrix `M` acts on the ray class field `K_(N)` over the Hilbert
class field through `σ_M = TauCeti.ClassFieldTheory.periodMatrixArtinHom e N M`. This file
identifies `σ_M` with Frobenius elements.

Let `π ∈ 𝓞 K` be nonzero, and suppose that the multiplication matrix of `e π`, reduced modulo `N`,
is `M`. Then `π` is prime to `N`, `σ_M` is the Artin symbol of the ideal `(π)`, and `σ_M` is the
arithmetic Frobenius at every prime of `K_(N)` above `(π)` when `(π)` is prime. Since the ray
class field is unramified there, it is the only one. Conversely, every level-`N` multiplication
matrix arises in this way from prime elements `π` of degree one, whose norms are infinitely many
rational primes. As every element of `Gal(K_(N)/H_K)` is some `σ_M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom_surjective`), each one is the Frobenius element at
primes `(π)` of degree one whose norms avoid any given finite set.

In Shimura's proof of the reciprocity law at a CM point, the action of `σ_M` on values of level-`N`
modular functions is computed at these Frobenius elements, where it is the `p`-th power map modulo
a prime above `(π)`.

## Main results

* `TauCeti.ClassFieldTheory.restrictScalars_periodMatrixArtinHom_eq_rayClassArtinEquiv_idealClass`:
  `σ_M` is the Artin symbol of `(π)` in `Gal(K_(N)/K)`.
* `TauCeti.ClassFieldTheory.isArithFrobAt_restrictScalars_periodMatrixArtinHom`: `σ_M` is an
  arithmetic Frobenius at every prime of `K_(N)` above `(π)`.
* `TauCeti.ClassFieldTheory.isArithFrobAt_iff_eq_restrictScalars_periodMatrixArtinHom`: it is the
  only one.
* `TauCeti.ClassFieldTheory.infinite_setOf_prime_exists_periodMulMatrix_eq`: every level-`N`
  multiplication matrix is the matrix of elements of `𝓞 K` of prime norm `p`, for infinitely many
  rational primes `p`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §7.
-/

public section

open NumberField QuadraticAlgebra TauCeti.GlobalNumberFields
open IsDedekindDomain (HeightOneSpectrum)

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
  (N : ℕ) [NeZero N]

/-- A nonzero element of `𝓞 K` whose multiplication matrix reduces modulo `N` to an invertible
multiplication matrix generates an ideal prime to `N`. -/
theorem span_singleton_mem_integralIdealsPrimeTo_spanNat_of_periodMulMatrix_eq
    {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} {π : 𝓞 K} (hπ0 : π ≠ 0)
    (hπ : (e π).periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) :
    Ideal.span {π} ∈ integralIdealsPrimeTo (Modulus.spanNat K N) := by
  have hu := (mk_eq_coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_iff e N π M).mpr hπ
  exact Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
    ⟨mt Ideal.span_singleton_eq_bot.mp hπ0, Ideal.Quotient.isUnit_mk_iff.mp (hu ▸ Units.isUnit _)⟩)

/-- **Every multiplication matrix comes from prime elements of degree one.** For every level-`N`
multiplication matrix `M`, there are infinitely many rational primes `p` that are the absolute
norm of the ideal `(π)` of an element `π ∈ 𝓞 K` whose multiplication matrix reduces to `M`
modulo `N`. Such an ideal `(π)` is prime of degree one, and prime to `N`. -/
theorem infinite_setOf_prime_exists_periodMulMatrix_eq
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    {p : ℕ | p.Prime ∧ ∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = p ∧
      (e π).periodMulMatrix.map (Int.castRingHom (ZMod N)) =
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))}.Infinite := by
  -- A nonzero lift `x` of the residue unit with multiplication matrix `M`.
  obtain ⟨x, hx0, hx⟩ := Ideal.Quotient.exists_ne_zero_mk_eq
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})
  have hJ := span_singleton_mem_integralIdealsPrimeTo_spanNat_of_periodMulMatrix_eq e N hx0
    ((mk_eq_coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_iff e N x M).mp hx)
  -- Infinitely many primes of degree one lie in the ray class of `(x)`, and their norms are
  -- infinitely many rational primes, since only finitely many ideals have a given norm.
  refine fun hfin ↦ (infinite_setOf_idealClass_eq_and_prime_absNorm (Modulus.spanNat K N)
    (idealClass _ ⟨_, hJ⟩)) ((hfin.preimage' (f := fun v : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm v.asIdeal) fun p _ ↦ ?_).subset ?_)
  · exact ((Ring.HasFiniteQuotients.finite_absNorm_eq p).preimage
      (fun v _ w _ h ↦ HeightOneSpectrum.ext h)).subset fun v hv ↦ hv
  · rintro v ⟨⟨hv, hclass⟩, hp⟩
    -- A prime in the ray class of `(x)` has a generator congruent to `x` modulo `N`.
    obtain ⟨c, hc, hcx, -⟩ := exists_span_eq_of_idealClass_eq hJ hclass
    refine ⟨hp, c, by rw [hc], ?_⟩
    rw [← mk_eq_coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_iff, ← hx]
    exact Ideal.Quotient.eq.mpr hcx

variable [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
  [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]

/-- **The multiplication matrix of `π` acts as the Artin symbol of `(π)`.** If the multiplication
matrix of `e π` reduces modulo `N` to `M`, the automorphism `σ_M` of `K_(N)` is, over `K`, the
Artin symbol of the ray class of the ideal `(π)`. -/
theorem restrictScalars_periodMatrixArtinHom_eq_rayClassArtinEquiv_idealClass
    {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} {π : 𝓞 K}
    (hπ : (e π).periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
    (hJ : Ideal.span {π} ∈ integralIdealsPrimeTo (Modulus.spanNat K N)) :
    (periodMatrixArtinHom e N M).restrictScalars K =
      rayClassArtinEquiv (Modulus.spanNat K N) (idealClass _ ⟨Ideal.span {π}, hJ⟩) := by
  -- The finite part of `Modulus.spanNat K N` is `Ideal.span {(N : 𝓞 K)}` by its exposed definition.
  rw [periodMatrixArtinHom_apply, restrictScalars_periodMatrixQuotientArtinEquiv_mk,
    idealClass_eq_residueRayClass (𝔪 := Modulus.spanNat K N) rfl (by simp)
      ((mk_eq_coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_iff e N π M).mpr hπ)]

/-- **Multiplication matrices of prime elements are Frobenius elements.** If the multiplication
matrix of a nonzero `e π` reduces modulo `N` to `M`, then `σ_M` is an arithmetic Frobenius at every
prime of `K_(N)` above `(π)`: it acts on the integers of `K_(N)` as the `𝔑(π)`-th power map
modulo such a prime. -/
theorem isArithFrobAt_restrictScalars_periodMatrixArtinHom
    {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} {π : 𝓞 K} (hπ0 : π ≠ 0)
    (hπ : (e π).periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
    (Q : Ideal (𝓞 (rayClassField (Modulus.spanNat K N)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {π})] :
    IsArithFrobAt (𝓞 K) ((periodMatrixArtinHom e N M).restrictScalars K) Q := by
  have hJ := span_singleton_mem_integralIdealsPrimeTo_spanNat_of_periodMulMatrix_eq e N hπ0 hπ
  rw [restrictScalars_periodMatrixArtinHom_eq_rayClassArtinEquiv_idealClass e N hπ hJ,
    rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ ⟨_, hJ⟩ Q

/-- **The Frobenius element above `(π)` is the multiplication matrix of `π`.** If the
multiplication matrix of a nonzero `e π` reduces modulo `N` to `M`, an automorphism of `K_(N)` over
`K` is an arithmetic Frobenius at a prime above `(π)` exactly when it is `σ_M`. The prime `(π)` is
prime to `N`, so it is unramified in `K_(N)`. -/
theorem isArithFrobAt_iff_eq_restrictScalars_periodMatrixArtinHom
    {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} {π : 𝓞 K} (hπ0 : π ≠ 0)
    (hπ : (e π).periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
    (Q : Ideal (𝓞 (rayClassField (Modulus.spanNat K N)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {π})] {σ : Gal(rayClassField (Modulus.spanNat K N)/K)} :
    IsArithFrobAt (𝓞 K) σ Q ↔ σ = (periodMatrixArtinHom e N M).restrictScalars K := by
  have hM := isArithFrobAt_restrictScalars_periodMatrixArtinHom e N hπ0 hπ Q
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ hM⟩
  -- `(π)` is prime to `N`, hence unramified in `K_(N)`, where Frobenius elements are unique.
  have hJ := span_singleton_mem_integralIdealsPrimeTo_spanNat_of_periodMulMatrix_eq e N hπ0 hπ
  have := (isAdmissibleModulus_rayClassField _).isUnramifiedAt_of_integralIdealsPrimeTo ⟨_, hJ⟩ Q
  exact isArithFrobAt_eq_of_isUnramifiedAt hσ hM

end TauCeti.ClassFieldTheory
