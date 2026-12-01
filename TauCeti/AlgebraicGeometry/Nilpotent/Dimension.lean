/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ChartFibers
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Orbit
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.WeightedDiagram
public import TauCeti.Algebra.Lie.Killing.Regular
public import TauCeti.Algebra.Lie.Sl2.RegularNilpotent
public import TauCeti.AlgebraicGeometry.Nilpotent.AdjointQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
public import TauCeti.RingTheory.KrullDimension.Quotient
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.Topology.KrullDimension.Basic

/-!
# Irreducibility and dimension of the nilpotent cone

Let `G = Spec H` be a connected affine algebraic group of finite type over an algebraically closed
field `k` of characteristic zero whose Lie algebra `𝔤` has nondegenerate Killing form. This file
proves that the nilpotent cone `𝒩 = Spec (Sym(𝔤*) ⧸ nilpotentConeIdeal k H)` is irreducible of
dimension `dim 𝔤 - rank 𝔤`, equal to the dimension of the regular nilpotent adjoint orbit.

## Proof outline

1. **Affine chart comparison (`TauCeti.SymmetricAlgebra.awaySndEquiv`)**: the standard affine chart
   `{t ≠ 0}` of `P(𝔤 × k)` is isomorphic to `Spec (Sym(𝔤*))`, and under this identification the
   affine orbit morphism `Spec H ⟶ Spec (Sym(𝔤*))` dual to `Comodule.orbitCoordinates e₀` agrees
   with `Comodule.projectiveOrbitMap (e₀, 1)`.
2. **Dense regular nilpotent orbit (`TauCeti.radical_nilpotentConeIdeal_eq_ker_orbitCoordinates`)**:
   let `e₀ ∈ 𝔤` be a regular nilpotent element. Since `G` acts trivially on invariant polynomials,
   `nilpotentConeIdeal k H ⊆ ker (orbitCoordinates e₀)`. Conversely, every regular nilpotent element
   lies in `G(k) · e₀` (`Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular`), and the regular
   nilpotent elements are Zariski dense among all nilpotent elements
   (`TauCeti.lift_eval_eq_zero_of_forall_isCentralizerRegular`). By Hilbert's Nullstellensatz,
   `(nilpotentConeIdeal k H).radical = RingHom.ker (orbitCoordinates e₀)`.
3. **Irreducibility and dimension**: since `H` is a domain (being reduced and connected), the
   radical of `nilpotentConeIdeal k H` is prime, so `nilpotentCone k H` is irreducible. Moreover,
   its Krull dimension equals the dimension of the closure of
   `Set.range (comap (orbitCoordinates e₀))`, which equals the dimension of the regular nilpotent
   orbit `G · e₀`, namely `finrank k (range (ad e₀)) = dim 𝔤 - rank 𝔤`.

## Main declarations

* `TauCeti.SymmetricAlgebra.awaySndEquiv`: the coordinate-ring isomorphism between `Sym(M*)` and the
  homogeneous localization of `Sym((M × R)*)` at the trivial coordinate `snd`.
* `TauCeti.exists_isNilpotent_ad_isCentralizerRegular`: existence of a regular nilpotent element.
* `TauCeti.nilpotentConeIdeal_le_ker_orbitCoordinates`: the nilpotent cone ideal vanishes on the
  orbit coordinate map of any nilpotent element.
* `TauCeti.radical_nilpotentConeIdeal_eq_ker_orbitCoordinates`: for a regular nilpotent `e₀`,
  `(nilpotentConeIdeal k H).radical = RingHom.ker (Comodule.orbitCoordinates e₀)`.
* `TauCeti.isPrime_radical_nilpotentConeIdeal` and `TauCeti.instIrreducibleSpaceNilpotentCone`:
  irreducibility of the nilpotent cone.
* `TauCeti.ringKrullDim_quotient_nilpotentConeIdeal` and
  `TauCeti.topologicalKrullDim_nilpotentCone`: `dim 𝒩 = dim 𝔤 - rank 𝔤`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963),
  327–404, Theorem 0.1 and §3.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §4.1.
* J. E. Humphreys, *Conjugacy Classes in Semisimple Algebraic Groups*, §6.2.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace TauCeti

universe u v

section AwaySnd

namespace SymmetricAlgebra

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def dehomogSndAlgHom :
    _root_.SymmetricAlgebra R (Module.Dual R (M × R)) →ₐ[R]
      _root_.SymmetricAlgebra R (Module.Dual R M) :=
  _root_.SymmetricAlgebra.lift <|
    _root_.SymmetricAlgebra.ι R (Module.Dual R M) ∘ₗ (LinearMap.inl R M R).dualMap +
      (Algebra.ofId R (_root_.SymmetricAlgebra R (Module.Dual R M))).toLinearMap ∘ₗ
        Module.Dual.eval R (M × R) (0, 1)

@[simp]
private theorem dehomogSndAlgHom_ι (Φ : Module.Dual R (M × R)) :
    dehomogSndAlgHom R M (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) Φ) =
      _root_.SymmetricAlgebra.ι R (Module.Dual R M) (Φ ∘ₗ LinearMap.inl R M R) +
        algebraMap R (_root_.SymmetricAlgebra R (Module.Dual R M)) (Φ (0, 1)) := by
  simp only [dehomogSndAlgHom, _root_.SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply, Module.Dual.eval_apply]
  rfl

private noncomputable def awaySndInvAlgHom :
    Away (homogeneousSubmodule R (Module.Dual R (M × R)))
        (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) (LinearMap.snd R M R)) →ₐ[R]
      _root_.SymmetricAlgebra R (Module.Dual R M) where
  toRingHom :=
    Away.lift (homogeneousSubmodule R (Module.Dual R (M × R)))
      (dehomogSndAlgHom R M).toRingHom (by simp)
  commutes' r := by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    change Away.lift (homogeneousSubmodule R (Module.Dual R (M × R)))
        (dehomogSndAlgHom R M).toRingHom _
        (algebraMap (homogeneousSubmodule R (Module.Dual R (M × R)) 0)
          (Away (homogeneousSubmodule R (Module.Dual R (M × R)))
            (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) (LinearMap.snd R M R)))
          (algebraMap R _ r)) = _
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]

/-- **Dehomogenizing at the last coordinate.** For any `R`-module `M`, the polynomial algebra
`Sym(M*)` is isomorphic to the homogeneous localization of `Sym((M × R)*)` at the trivial
coordinate `snd`. -/
noncomputable def awaySndEquiv :
    _root_.SymmetricAlgebra R (Module.Dual R M) ≃ₐ[R]
      Away (homogeneousSubmodule R (Module.Dual R (M × R)))
        (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) (LinearMap.snd R M R)) :=
  AlgEquiv.ofAlgHom
    (_root_.SymmetricAlgebra.lift
      (awayLinearMap R (LinearMap.snd R M R) ∘ₗ (LinearMap.fst R M R).dualMap))
    (awaySndInvAlgHom R M)
    (by
      refine Away.algHom_ext (ι_mem_homogeneousSubmodule R (Module.Dual R (M × R))
        (LinearMap.snd R M R)) fun n a ha ↦ ?_
      have ha' : a ∈ homogeneousSubmodule R (Module.Dual R (M × R)) n := by
        simpa only [smul_eq_mul, mul_one] using ha
      rw [AlgHom.apply_awayMk_eq_lift_chartFunctional _ ha',
        AlgHom.apply_awayMk_eq_lift_chartFunctional _ ha']
      congr 2
      ext Φ
      simp only [AlgHom.chartFunctional_apply, AlgHom.comp_apply, AlgHom.id_apply]
      have heval :
          awaySndInvAlgHom R M
              (Away.mk (homogeneousSubmodule R (Module.Dual R (M × R)))
                (ι_mem_homogeneousSubmodule R (Module.Dual R (M × R)) (LinearMap.snd R M R))
                1 (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) Φ) (by simp)) =
            _root_.SymmetricAlgebra.ι R (Module.Dual R M) (Φ ∘ₗ LinearMap.inl R M R) +
              algebraMap R (_root_.SymmetricAlgebra R (Module.Dual R M)) (Φ (0, 1)) := by
        simp [awaySndInvAlgHom]
      rw [heval, map_add, _root_.SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
        AlgHom.commutes, awayLinearMap_apply]
      simp only [val_add, Away.val_mk, val_algebraMap]
      let f := _root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) (LinearMap.snd R M R)
      let s : Submonoid.powers f := ⟨f ^ 1, ⟨1, rfl⟩⟩
      have hdecomp :
          Φ = (Φ ∘ₗ LinearMap.inl R M R) ∘ₗ LinearMap.fst R M R +
            Φ (0, 1) • LinearMap.snd R M R := by
        refine LinearMap.ext fun ⟨m, c⟩ ↦ ?_
        have hvec : (m, c) = (m, (0 : R)) + c • ((0 : M), (1 : R)) := by ext <;> simp
        rw [hvec, map_add, map_smul]
        simp [smul_eq_mul, mul_comm]
      have hmk :
          algebraMap R (Localization.Away f) (Φ (0, 1)) =
            Localization.mk
              (algebraMap R (_root_.SymmetricAlgebra R (Module.Dual R (M × R))) (Φ (0, 1)) * f)
              s := by
        rw [IsScalarTower.algebraMap_apply R (_root_.SymmetricAlgebra R (Module.Dual R (M × R)))
          (Localization.Away f), ← Localization.mk_one_eq_algebraMap,
          Localization.mk_eq_mk_iff, Localization.r_eq_r']
        exact ⟨1, by simp [s, pow_one, mul_comm]⟩
      change Localization.mk _ s + algebraMap R (Localization.Away f) (Φ (0, 1)) = _
      rw [hmk, Localization.add_mk_self]
      congr 1
      conv_rhs => rw [hdecomp, map_add, map_smul]
      rw [Algebra.smul_def]
      rfl)
    (by
      refine _root_.SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ ?_
      change awaySndInvAlgHom R M (_root_.SymmetricAlgebra.lift
        (awayLinearMap R (LinearMap.snd R M R) ∘ₗ (LinearMap.fst R M R).dualMap)
          (_root_.SymmetricAlgebra.ι R (Module.Dual R M) φ)) =
        _root_.SymmetricAlgebra.ι R (Module.Dual R M) φ
      rw [_root_.SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, awayLinearMap_apply]
      have hval :
          awaySndInvAlgHom R M
              (Away.mk (homogeneousSubmodule R (Module.Dual R (M × R)))
                (ι_mem_homogeneousSubmodule R (Module.Dual R (M × R)) (LinearMap.snd R M R))
                1 (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R))
                  ((LinearMap.fst R M R).dualMap φ)) (by simp)) =
            _root_.SymmetricAlgebra.ι R (Module.Dual R M)
                ((φ ∘ₗ LinearMap.fst R M R) ∘ₗ LinearMap.inl R M R) +
              algebraMap R (_root_.SymmetricAlgebra R (Module.Dual R M))
                ((φ ∘ₗ LinearMap.fst R M R) (0, 1)) := by
        simp [awaySndInvAlgHom]
        rfl
      rw [hval]
      have h1 : (φ ∘ₗ LinearMap.fst R M R) ∘ₗ LinearMap.inl R M R = φ := by
        ext _
        simp
      have h2 : (φ ∘ₗ LinearMap.fst R M R) (0, 1) = 0 := by simp
      rw [h1, h2, map_zero, add_zero])

@[simp]
private theorem awaySndEquiv_ι (φ : Module.Dual R M) :
    awaySndEquiv R M (_root_.SymmetricAlgebra.ι R (Module.Dual R M) φ) =
      Away.mk (homogeneousSubmodule R (Module.Dual R (M × R)))
        (ι_mem_homogeneousSubmodule R (Module.Dual R (M × R)) (LinearMap.snd R M R)) 1
        (_root_.SymmetricAlgebra.ι R (Module.Dual R (M × R)) (φ ∘ₗ LinearMap.fst R M R))
        (by simp) := by
  simp [awaySndEquiv]
  rfl

end SymmetricAlgebra

end AwaySnd

section OrbitCoordinatesChart

attribute [local instance] Comodule.prodTrivial

/-- Under the affine chart identification `awaySndEquiv`, the homogeneous orbit coordinates of
`(m, 1)` in `M × k` pull back to the affine orbit coordinates of `m` in `M`. -/
private theorem awayLift_orbitCoordinates_comp_awaySndEquiv
    {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] (m : M)
    (hm : IsUnit (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)))) :
    (Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm).comp
        (SymmetricAlgebra.awaySndEquiv k M).toAlgHom.toRingHom =
      (Comodule.orbitCoordinates (R := k) (H := H) m).toRingHom := by
  have h1 :
      { toRingHom :=
          (Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
            (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm).comp
            (SymmetricAlgebra.awaySndEquiv k M).toAlgHom.toRingHom
        commutes' := fun r ↦ by
          change Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
              (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm
              ((SymmetricAlgebra.awaySndEquiv k M) (algebraMap k _ r)) = algebraMap k H r
          rw [AlgEquiv.commutes, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
          change Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
              (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm
              (algebraMap (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)) 0)
                (Away (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
                  (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)))
                (algebraMap k _ r)) = _
          simp only [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] } =
        Comodule.orbitCoordinates (R := k) (H := H) m := by
    refine _root_.SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ ?_
    change Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (Comodule.orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm
        (SymmetricAlgebra.awaySndEquiv k M (_root_.SymmetricAlgebra.ι k (Module.Dual k M) φ)) =
      Comodule.orbitCoordinates (R := k) (H := H) m
        (_root_.SymmetricAlgebra.ι k (Module.Dual k M) φ)
    rw [SymmetricAlgebra.awaySndEquiv_ι, Away.lift_mk, pow_one]
    have hfst0 : (φ ∘ₗ LinearMap.fst k M k) (0, (1 : k)) = 0 := by simp
    have hfstl : (φ ∘ₗ LinearMap.fst k M k) ∘ₗ LinearMap.inl k M k = φ := by
      ext _; simp
    simp [Comodule.orbitCoordinates_ι, Comodule.matrixCoefficient_prodTrivial, hfst0, hfstl]
  exact congrArg AlgHom.toRingHom h1

end OrbitCoordinatesChart

section NilpotentConeDimension

attribute [local instance] Derivation.adjointComodule

/-- **Existence of a regular nilpotent element.** Every finite-dimensional Lie algebra with
nondegenerate Killing form over an algebraically closed field of characteristic zero contains an
`ad`-nilpotent element whose centralizer has minimal dimension. -/
theorem exists_isNilpotent_ad_isCentralizerRegular (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] (L : Type*) [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieAlgebra.IsKilling k L] :
    ∃ e : L, IsNilpotent (LieAlgebra.ad k L e) ∧ LieAlgebra.IsCentralizerRegular k e := by
  obtain ⟨H, _, ⟨b⟩⟩ := exists_isCartanSubalgebra_base k L
  obtain ⟨e, he, hreg⟩ := exists_mem_positiveNilradical_isCentralizerRegular b
  exact ⟨e, isNilpotent_toEnd_of_mem_positiveNilradical he, hreg⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => _root_.SymmetricAlgebra k (Module.Dual k 𝔤)

omit [IsAlgClosed k] in
/-- For any `ad`-nilpotent element `x ∈ 𝔤`, the ideal of the nilpotent cone lies in the kernel of
its orbit coordinate homomorphism `orbitCoordinates x : Sym(𝔤*) →ₐ[k] H`. -/
theorem nilpotentConeIdeal_le_ker_orbitCoordinates [LieAlgebra.IsKilling k 𝔤] {x : 𝔤}
    (hx : IsNilpotent (LieAlgebra.ad k 𝔤 x)) :
    nilpotentConeIdeal k H ≤ RingHom.ker (Comodule.orbitCoordinates (H := H) x) := by
  let _ := Comodule.dual k H 𝔤
  have hcoact_eq :
      Comodule.symmetricAlgebraCoact k H (Module.Dual k 𝔤) =
        @ComoduleAlgebra.coactAlgHom k H P _ _ _ _ _ (adjointPolynomialComoduleAlgebra k H) := by
    let _ := adjointPolynomialComoduleAlgebra k H
    refine _root_.SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ ?_
    change Comodule.symmetricAlgebraCoact k H (Module.Dual k 𝔤)
        (_root_.SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ) =
      ComoduleAlgebra.coactAlgHom k H P (_root_.SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ)
    rw [ComoduleAlgebra.coactAlgHom_apply, Comodule.symmetricAlgebraCoact_ι, Comodule.dual_coact,
      adjointPolynomialComoduleAlgebra_coact_ι]
  refine nilpotentConeIdeal_le_iff.mpr fun p hp hp₀ ↦ ?_
  have hcoact : Comodule.symmetricAlgebraCoact k H (Module.Dual k 𝔤) p = p ⊗ₜ[k] (1 : H) := by
    rw [hcoact_eq]
    let _ := adjointPolynomialComoduleAlgebra k H
    rw [ComoduleAlgebra.coactAlgHom_apply]
    exact mem_adjointInvariantPolynomials.mp hp
  rw [RingHom.mem_ker, Comodule.orbitCoordinates_eq_lift_symmetricAlgebraCoact x p, hcoact]
  have hx0 : _root_.SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p = 0 :=
    nilpotentConeIdeal_le_ker_lift_eval_of_isNilpotent hx
      (mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials hp hp₀)
  simp [hx0]

private theorem isDomain_of_connectedSpace (k : Type u) [Field k] [CharZero k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] :
    IsDomain H := by
  have : IrreducibleSpace (PrimeSpectrum H) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k
      (H := CommHopfAlgCat.of k H)
  have : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero k H
  have hbot : (⊥ : Ideal H).IsPrime := by
    simpa using (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      (inferInstance : IrreducibleSpace (PrimeSpectrum H)))
  exact IsDomain.of_bot_isPrime H

section Connected

variable [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]

/-- **Dense regular nilpotent orbit.** For a connected finite-type affine group over an
algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the radical of
the nilpotent cone ideal equals the kernel of the orbit coordinate map of any regular nilpotent
element `e₀`. -/
theorem radical_nilpotentConeIdeal_eq_ker_orbitCoordinates {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    (nilpotentConeIdeal k H).radical =
      RingHom.ker (Comodule.orbitCoordinates (R := k) (H := H) e₀) := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  have hprime : (RingHom.ker (Comodule.orbitCoordinates (R := k) (H := H) e₀)).IsPrime :=
    RingHom.ker_isPrime _
  refine le_antisymm
    ((hprime.radical_le_iff).mpr (nilpotentConeIdeal_le_ker_orbitCoordinates he₀)) fun p hp ↦ ?_
  -- Every regular nilpotent `y` lies in `G(k) · e₀`, so `p` vanishes at every regular nilpotent.
  have hreg_zero : ∀ y : 𝔤, IsNilpotent (LieAlgebra.ad k 𝔤 y) →
      LieAlgebra.IsCentralizerRegular k y →
      _root_.SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) p = 0 := by
    intro y hy hregy
    obtain ⟨g, rfl⟩ := (Comodule.VectorOrbit.mk_eq_mk_iff (k := k) (H := H)).mp
      (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular (k := k) (H := H) he₀ hy hreg hregy)
    rw [← Comodule.comp_orbitCoordinates, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  -- By density of regular nilpotents, `p` vanishes at every `ad`-nilpotent element of `𝔤`.
  have hnilp_zero : ∀ x : 𝔤, IsNilpotent (LieAlgebra.ad k 𝔤 x) →
      _root_.SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p = 0 :=
    fun x hx ↦ lift_eval_eq_zero_of_forall_isCentralizerRegular hreg_zero hx
  -- Hilbert's Nullstellensatz in a basis of `𝔤` places `p` in the radical.
  let b := Module.finBasis k 𝔤
  let e : P ≃ₐ[k] MvPolynomial (Fin (Module.finrank k 𝔤)) k :=
    _root_.SymmetricAlgebra.equivMvPolynomial b.dualBasis
  have hmem : e p ∈ ((nilpotentConeIdeal k H).map e.toRingHom).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    let x : 𝔤 := b.equivFun.symm v
    have hvx : b.equivFun x = v := b.equivFun.apply_symm_apply v
    have hx_nilp : IsNilpotent (LieAlgebra.ad k 𝔤 x) := by
      refine isNilpotent_ad_of_nilpotentConeIdeal_le_ker_lift_eval
        (H := FiniteTypeCommHopfAlgCat.of k H) fun q hq ↦ ?_
      rw [RingHom.mem_ker, b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis, hvx,
        ← MvPolynomial.aeval_eq_eval]
      exact hv (e q) (Ideal.mem_map_of_mem e.toRingHom hq)
    rw [MvPolynomial.aeval_eq_eval, ← hvx,
      ← b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]
    exact hnilp_zero x hx_nilp
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn
  exact ((Ideal.mem_map_iff_of_surjective _ e.surjective).mp hn).elim fun q ⟨hq, hqp⟩ ↦
    e.injective hqp ▸ hq

/-- **The radical of the nilpotent cone ideal is prime.** -/
theorem isPrime_radical_nilpotentConeIdeal :
    (nilpotentConeIdeal k H).radical.IsPrime := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨e₀, he₀, hreg⟩ := exists_isNilpotent_ad_isCentralizerRegular k 𝔤
  rw [radical_nilpotentConeIdeal_eq_ker_orbitCoordinates he₀ hreg]
  exact RingHom.ker_isPrime _

/-- **Irreducibility of the nilpotent cone.** For a connected affine group of finite type over an
algebraically closed field of characteristic zero with Killing Lie algebra, the nilpotent cone is
an irreducible topological space. -/
instance instIrreducibleSpaceNilpotentCone : IrreducibleSpace (nilpotentCone k H) := by
  change IrreducibleSpace (PrimeSpectrum (P ⧸ nilpotentConeIdeal k H))
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  let I := nilpotentConeIdeal k H
  have hp : I.radical.IsPrime := isPrime_radical_nilpotentConeIdeal (k := k) (H := H)
  have hnil : nilradical (P ⧸ I) = I.radical.map (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mem_nilradical, IsNilpotent, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    simp only [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨a, ⟨n, hn⟩, rfl⟩
    · rintro ⟨b, ⟨n, hn⟩, hba⟩
      have hb : b ∈ I.radical := ⟨n, hn⟩
      have hab : a - b ∈ I.radical :=
        Ideal.le_radical (Ideal.Quotient.eq.mp hba.symm)
      have ha : a ∈ I.radical := by simpa using I.radical.add_mem hb hab
      exact ha
  rw [hnil]
  refine ⟨?_, ?_⟩
  · intro htop
    rw [Ideal.eq_top_iff_one,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at htop
    obtain ⟨a, ha, ha1⟩ := htop
    have h1a : 1 - a ∈ I.radical := by
      have h : Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I a := by simpa using ha1.symm
      exact Ideal.le_radical (Ideal.Quotient.eq.mp h)
    exact hp.ne_top ((Ideal.eq_top_iff_one I.radical).mpr (by simpa using I.radical.add_mem h1a ha))
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hxy
    obtain ⟨c, hc, hcab⟩ := hxy
    have hab : a * b ∈ I.radical := by
      have hdiff : a * b - c ∈ I.radical := Ideal.le_radical (Ideal.Quotient.eq.mp hcab.symm)
      simpa using I.radical.add_mem hc hdiff
    rcases hp.mem_or_mem hab with ha | hb
    · exact Or.inl (Ideal.mem_map_of_mem _ ha)
    · exact Or.inr (Ideal.mem_map_of_mem _ hb)

attribute [local instance] Comodule.prodTrivial in
/-- **Orbit-closure dimension of the nilpotent cone.** The Krull dimension of the nilpotent cone
equals the Krull dimension of the regular nilpotent adjoint orbit `G · e₀`. -/
theorem topologicalKrullDim_nilpotentCone_eq_range_projectiveOrbitMap {e₀ : 𝔤}
    (he₀ : IsNilpotent (LieAlgebra.ad k 𝔤 e₀)) (hreg : LieAlgebra.IsCentralizerRegular k e₀) :
    topologicalKrullDim (nilpotentCone k H) =
      topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H)
        ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀))) := by
  let I := nilpotentConeIdeal k H
  let φ : P →+* H := (Comodule.orbitCoordinates (R := k) (H := H) e₀).toRingHom
  let f := Comodule.projectiveOrbitMap (H := H) ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀)
  let u := Proj.awayι (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (𝔤 × k)))
    (_root_.SymmetricAlgebra.ι k (Module.Dual k (𝔤 × k)) (LinearMap.snd k 𝔤 k))
    (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (𝔤 × k))
      (LinearMap.snd k 𝔤 k)) one_pos
  let ψ : Away (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (𝔤 × k)))
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (𝔤 × k)) (LinearMap.snd k 𝔤 k)) →+* P :=
    (SymmetricAlgebra.awaySndEquiv k 𝔤).symm.toRingEquiv.toRingHom
  let j := Spec.map (CommRingCat.ofHom ψ) ≫ u
  have hu :
      IsUnit (Comodule.matrixCoefficient (C := H) (LinearMap.snd k 𝔤 k) ((e₀, 1) : 𝔤 × k)) := by
    have hsnd0 : LinearMap.snd k 𝔤 k (0, (1 : k)) = 1 := rfl
    have hsndl : LinearMap.snd k 𝔤 k ∘ₗ LinearMap.inl k 𝔤 k = 0 := by ext _; simp
    simp [Comodule.matrixCoefficient_prodTrivial, hsnd0, hsndl]
  have hu_coord : IsUnit (Comodule.orbitCoordinates (H := H) ((e₀, 1) : 𝔤 × k)
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (𝔤 × k)) (LinearMap.snd k 𝔤 k))) := by
    simpa [Comodule.orbitCoordinates_ι] using hu
  have hspec_chart := Comodule.projectiveOrbitMap_SpecMap_eq_awayLift
    (R := k) (H := H) ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀)
    (AlgHom.id k H) (LinearMap.snd k 𝔤 k) hu
  simp only [AlgHom.id_comp] at hspec_chart
  have hcomp_lift :
      Away.lift (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (𝔤 × k)))
          (Comodule.orbitCoordinates (H := H) ((e₀, 1) : 𝔤 × k)).toRingHom hu_coord =
        φ.comp ψ := by
    ext x
    obtain ⟨y, rfl⟩ := (SymmetricAlgebra.awaySndEquiv k 𝔤).surjective x
    have hcomp := RingHom.congr_fun (awayLift_orbitCoordinates_comp_awaySndEquiv e₀ hu_coord) y
    simpa [ψ, φ] using hcomp
  have hf_eq : f = Spec.map (CommRingCat.ofHom φ) ≫ j := by
    have hid : Spec.map (CommRingCat.ofHom (AlgHom.id k H).toRingHom) = 𝟙 (Spec (.of H)) := by
      simp [AlgHom.toRingHom_eq_coe]
    rw [← Category.id_comp f, ← hid]
    rw [hspec_chart, hcomp_lift, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hiso_ring : IsIso (CommRingCat.ofHom ψ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (SymmetricAlgebra.awaySndEquiv k 𝔤).symm.bijective
  have hiso : IsIso (Spec.map (CommRingCat.ofHom ψ)) := inferInstance
  have hj_open : IsOpenImmersion j := inferInstance
  let S : Set (Spec (.of P)) := Set.range (PrimeSpectrum.comap φ)
  have hpre : j.base ⁻¹' Set.range f = S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_range, hf_eq]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, j.isOpenEmbedding.injective (show j (PrimeSpectrum.comap φ y) = j x from hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  have hsub : Set.range f ⊆ Set.range j.base := by
    rintro _ ⟨y, rfl⟩
    rw [hf_eq]
    exact ⟨_, rfl⟩
  have hS_lc : IsLocallyClosed S := by
    rw [← hpre]
    exact (Comodule.isLocallyClosed_range_projectiveOrbitMap (H := H)
      ((e₀, 1) : 𝔤 × k) (Module.isUnimodular_mk_one e₀)).preimage j.isOpenEmbedding.continuous
  have hdim_S : topologicalKrullDim S = topologicalKrullDim (Set.range f) := by
    rw [← hpre, j.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage (Set.range f),
      Set.inter_eq_left.mpr hsub]
  have hdim_cl : topologicalKrullDim (closure S) = topologicalKrullDim S :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed
      (Spec.algebraMap k P) hS_lc
  have hcl_eq :
      @closure (PrimeSpectrum P) _ (Set.range (PrimeSpectrum.comap φ)) =
        PrimeSpectrum.zeroLocus (I.radical : Set P) := by
    rw [PrimeSpectrum.closure_range_comap,
      radical_nilpotentConeIdeal_eq_ker_orbitCoordinates he₀ hreg]
    rfl
  have hzero_eq :
      PrimeSpectrum.zeroLocus (I.radical : Set P) = PrimeSpectrum.zeroLocus (I : Set P) :=
    PrimeSpectrum.zeroLocus_radical (I := I)
  have hzero_dim :
      topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set P)) =
        topologicalKrullDim (closure S) := by
    rw [← hzero_eq, ← hcl_eq]
    rfl
  calc
    topologicalKrullDim (nilpotentCone k H) = ringKrullDim (P ⧸ I) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of (P ⧸ I))
    _ = topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set P)) :=
      (Ideal.topologicalKrullDim_zeroLocus I).symm
    _ = topologicalKrullDim (closure S) := hzero_dim
    _ = topologicalKrullDim S := hdim_cl
    _ = topologicalKrullDim (Set.range f) := hdim_S

/-- **Dimension of the nilpotent cone (coordinate ring).** For a connected affine group of finite
type over an algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the
coordinate ring of the nilpotent cone has Krull dimension `dim 𝔤 - rank 𝔤`. -/
theorem ringKrullDim_quotient_nilpotentConeIdeal :
    ringKrullDim (P ⧸ nilpotentConeIdeal k H) =
      ((Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨e₀, he₀, hreg⟩ := exists_isNilpotent_ad_isCentralizerRegular k 𝔤
  have hdim := topologicalKrullDim_nilpotentCone_eq_range_projectiveOrbitMap (k := k) (H := H)
    he₀ hreg
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of _)] at hdim
  rw [hdim, topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad e₀]
  have hrk := LieAlgebra.isCentralizerRegular_iff_finrank_range_ad_add_rank_eq.mp hreg
  have hsub : Module.finrank k (LinearMap.range (LieAlgebra.ad k 𝔤 e₀)) =
      Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 := by omega
  rw [hsub]

/-- **Dimension of the nilpotent cone (scheme).** For a connected affine group of finite type over
an algebraically closed field of characteristic zero with Killing Lie algebra `𝔤`, the nilpotent
cone has topological Krull dimension `dim 𝔤 - rank 𝔤`. -/
theorem topologicalKrullDim_nilpotentCone :
    topologicalKrullDim (nilpotentCone k H) =
      ((Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 : ℕ) : WithBot ℕ∞) := by
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec (.of _),
    ringKrullDim_quotient_nilpotentConeIdeal]

end Connected

end NilpotentConeDimension

end TauCeti
