/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Smooth affine group schemes with prescribed geometric fibers

Given a property `P k` of finite-type affine groups over each field `k`, a finite-type affine
group scheme over `Spec R` is smooth with geometric fibers in `P` when it is smooth over `R` and
each scalar extension `k ⊗[R] H` to an algebraically closed field `k` satisfies `P k`. Reductive
and semisimple group schemes over a ring are the instances of this construction.

The construction inherits invariance under coordinate-Hopf-algebra isomorphism and stability under
arbitrary base change from the fieldwise property, and it is stable under direct products when
the fieldwise property is stable under products over algebraically closed fields.
It descends along faithfully flat base change when the fieldwise property descends along
extensions of algebraically closed fields.

Over a local domain of dimension at most one, such as a discrete valuation ring, there are only two
fibers, over the fraction field and over the residue field, and when the fieldwise property is
stable under extension to algebraically closed fields it suffices to test these two.

## Main declarations

* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver`: smooth affine group schemes over a ring whose
  geometric fibers satisfy a given fieldwise property.
* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver.baseChange`: the condition is preserved by
  arbitrary base change.
* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver.tensorProduct`: the condition is preserved by
  direct products when the fieldwise property is.
* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver.of_baseChange_of_faithfullyFlat`: the condition
  descends along faithfully flat base change when the fieldwise property descends along
  extensions of algebraically closed fields.
* `TauCeti.FiniteTypeCommHopfAlgCat.baseChange_of_fractionField_of_residueField`: over a local
  domain of dimension at most one, a fieldwise property of the generic and special fibers holds for
  all geometric fibers.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

/-- A finite-type affine group scheme over a commutative ring is smooth with geometric fibers in
`P` when it is smooth and its scalar extension to every algebraically closed field `k` satisfies
`P k`. -/
def smoothFiberwiseCommHopfAlgPropertyOver
    (P : ∀ (k : Type u) [Field k], ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k))
    (R : Type u) [CommRing R] : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} R) :=
  fun H ↦ Algebra.Smooth R H ∧
    ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
      P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H)

/-- The geometric-fiber characterization of `smoothFiberwiseCommHopfAlgPropertyOver`. -/
@[simp]
theorem smoothFiberwiseCommHopfAlgPropertyOver_iff
    (P : ∀ (k : Type u) [Field k], ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k))
    (R : Type u) [CommRing R] (H : FiniteTypeCommHopfAlgCat.{u, u} R) :
    smoothFiberwiseCommHopfAlgPropertyOver P R H ↔
      Algebra.Smooth R H ∧
        ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
          P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) :=
  Iff.rfl

/-- **The fibers over a local domain of dimension at most one.** Let `R` be a local domain of
dimension at most one, for instance a discrete valuation ring, with fraction field `K` and residue
field `κ`, and let `P` be a fieldwise property of affine groups that is stable under extension to
algebraically closed fields. If the generic fiber `K ⊗[R] H` and the special fiber `κ ⊗[R] H` of an
affine group scheme satisfy `P`, then so does every geometric fiber: the kernel of `R → k` is zero
or the maximal ideal, so `R → k` factors through `K` or `κ`. -/
theorem FiniteTypeCommHopfAlgCat.baseChange_of_fractionField_of_residueField
    {P : ∀ (k : Type u) [Field k], ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k)}
    [∀ (k : Type u) [Field k], (P k).IsClosedUnderIsomorphisms]
    (hP : ∀ (E k : Type u) [Field E] [Field k] [Algebra E k] [IsAlgClosed k]
      (G : FiniteTypeCommHopfAlgCat.{u, u} E),
      P E G → P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) G))
    {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hK : P K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
    (hκ : P (IsLocalRing.ResidueField R)
      (FiniteTypeCommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField R) H))
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] :
    P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) := by
  -- It suffices to factor `R → k` through a field `E` over which the fiber satisfies `P`.
  have key (E : Type u) [Field E] [Algebra R E] (g : E →+* k)
      (hg : ∀ r, algebraMap R k r = g (algebraMap R E r))
      (hE : P E (FiniteTypeCommHopfAlgCat.baseChange (K := E) H)) :
      P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) := by
    let _ : Algebra E k := g.toAlgebra
    have : IsScalarTower R E k := .of_algebraMap_eq hg
    exact (P k).prop_of_iso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) R k H)
      (hP E k _ hE)
  by_cases h : RingHom.ker (algebraMap R k) = ⊥
  · have hinj : Function.Injective (algebraMap R k) := (RingHom.injective_iff_ker_eq_bot _).mpr h
    exact key K (IsFractionRing.lift hinj) (fun r ↦ (IsFractionRing.lift_algebraMap hinj r).symm) hK
  · have hker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime h (RingHom.ker_isPrime _))
    have : IsLocalHom (algebraMap R k) := ⟨fun r hr ↦ by
      rw [← IsLocalRing.notMem_maximalIdeal, ← hker, RingHom.mem_ker]
      exact hr.ne_zero⟩
    exact key _ (IsLocalRing.ResidueField.lift (algebraMap R k)) (fun _ ↦ rfl) hκ

namespace smoothFiberwiseCommHopfAlgPropertyOver

variable {P : ∀ (k : Type u) [Field k], ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k)}
  {R : Type u} [CommRing R] {H : FiniteTypeCommHopfAlgCat.{u, u} R}

/-- Smoothness with geometric fibers in a property closed under isomorphisms is invariant under
coordinate-Hopf-algebra isomorphism. -/
instance [∀ (k : Type u) [Field k], (P k).IsClosedUnderIsomorphisms] :
    (smoothFiberwiseCommHopfAlgPropertyOver P R).IsClosedUnderIsomorphisms where
  of_iso e hH := by
    refine ⟨?_, ?_⟩
    · apply (smoothCommHopfAlgProperty_iff _).mp
      exact (smoothCommHopfAlgProperty R).prop_of_iso
        ((finiteTypeCommHopfAlgProperty R).ι.mapIso e)
        ((smoothCommHopfAlgProperty_iff _).mpr hH.1)
    · intro k _ _ _
      exact (P k).prop_of_iso
        ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := k)).mapIso e) (hH.2 k)

/-- A group scheme with prescribed geometric fibers is smooth over its base. -/
theorem smooth (hH : smoothFiberwiseCommHopfAlgPropertyOver P R H) : Algebra.Smooth R H :=
  hH.1

/-- Every geometric fiber of a group scheme with geometric fibers in `P` satisfies `P`. -/
theorem geometricFiber (hH : smoothFiberwiseCommHopfAlgPropertyOver P R H)
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] :
    P k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) :=
  hH.2 k

/-- Smoothness with geometric fibers in a property closed under isomorphisms is preserved by
arbitrary base change. -/
theorem baseChange [∀ (k : Type u) [Field k], (P k).IsClosedUnderIsomorphisms]
    (hH : smoothFiberwiseCommHopfAlgPropertyOver P R H)
    (S : Type u) [CommRing S] [Algebra R S] :
    smoothFiberwiseCommHopfAlgPropertyOver P S
      (FiniteTypeCommHopfAlgCat.baseChange (K := S) H) := by
  let _ : Algebra.Smooth R H := hH.smooth
  refine ⟨inferInstance, ?_⟩
  intro k _ _ _
  let _ : Algebra R k := (algebraMap S k).comp (algebraMap R S) |>.toAlgebra
  let _ : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (P k).prop_of_iso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := S) R k H).symm
    (hH.geometricFiber k)

/-- **Direct products preserve smoothness with prescribed geometric fibers** when the fieldwise
property is preserved by direct products over algebraically closed fields. The tensor product is
the coordinate Hopf algebra of the direct product of groups. -/
theorem tensorProduct [∀ (k : Type u) [Field k], (P k).IsClosedUnderIsomorphisms]
    (hP : ∀ (k : Type u) [Field k] [IsAlgClosed k] (H K : FiniteTypeCommHopfAlgCat.{u, u} k),
      P k H → P k K → P k (FiniteTypeCommHopfAlgCat.tensorProduct H K))
    {K : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hH : smoothFiberwiseCommHopfAlgPropertyOver P R H)
    (hK : smoothFiberwiseCommHopfAlgPropertyOver P R K) :
    smoothFiberwiseCommHopfAlgPropertyOver P R (FiniteTypeCommHopfAlgCat.tensorProduct H K) :=
  ⟨FiniteTypeCommHopfAlgCat.smooth_tensorProduct hH.smooth hK.smooth, fun k _ _ _ ↦
    (P k).prop_of_iso (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso k H K).symm
      (hP k _ _ (hH.geometricFiber k) (hK.geometricFiber k))⟩

/-- **Smoothness with prescribed geometric fibers descends along faithfully flat base change**
when the fieldwise property descends along extensions of algebraically closed fields: if `R → S`
is faithfully flat and `S ⊗[R] H` is smooth over `S` with geometric fibers in `P`, then so is `H`
over `R`. -/
theorem of_baseChange_of_faithfullyFlat [∀ (k : Type u) [Field k], (P k).IsClosedUnderIsomorphisms]
    (hP : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
      (G : FiniteTypeCommHopfAlgCat.{u, u} k),
      P K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G) → P k G)
    (S : Type u) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (hH : smoothFiberwiseCommHopfAlgPropertyOver P S
      (FiniteTypeCommHopfAlgCat.baseChange (K := S) H)) :
    smoothFiberwiseCommHopfAlgPropertyOver P R H := by
  let _ : Algebra.Smooth S (S ⊗[R] H) := hH.smooth
  refine ⟨Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat S, fun k _ _ _ ↦ ?_⟩
  -- The algebraic closure `K` of a residue field of the nonzero ring `k ⊗[R] S` is an
  -- algebraically closed extension of both `k` and `S` over `R`.
  let _ : Algebra S (k ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k ⊗[R] S)
  let _ : Field (k ⊗[R] S ⧸ m) := Ideal.Quotient.field m
  let K := AlgebraicClosure (k ⊗[R] S ⧸ m)
  let eS := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := S) R K H
  let ek := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := k) R K H
  exact hP k K _ <| (P K).prop_of_iso (eS ≪≫ ek.symm) (hH.geometricFiber K)

end smoothFiberwiseCommHopfAlgPropertyOver

end TauCeti
