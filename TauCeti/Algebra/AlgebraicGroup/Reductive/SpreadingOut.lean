/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.TraceDatum
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.Smooth.Generic
import TauCeti.RingTheory.Smooth.GeometricallyIntegral
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Reductivity spreads out from the generic fibre

Let `A` be a domain with fraction field `K` of characteristic zero, and let `G` be an affine group
scheme of finite type over `A` whose generic fibre is a connected reductive group. Then `G` is a
reductive group scheme over a nonempty principal open subset of `Spec A`: it is smooth there, and
all its geometric fibres are connected reductive groups. The base need not be noetherian, and the
residue characteristics can be positive.

The three conditions spread out separately. Smoothness and geometric connectedness of the fibres are
properties of the underlying algebra (`TauCeti.exists_ne_zero_forall_smooth_tensorProduct` and
`TauCeti.exists_ne_zero_forall_isDomain_tensorProduct`). For the unipotent radical, a faithful
representation of the geometric generic fibre is completely reducible, since the characteristic is
zero, and this is witnessed by a trace form with invertible determinant
(`TauCeti.FaithfulTraceDatum`). Such a witness is defined over a finitely generated extension of
`A`, and it specializes to the geometric fibres over a nonempty open subset of `Spec A`, where it
shows that the unipotent radical is trivial.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.of_faithfulTraceDatum`: a smooth connected group over a
  field with a faithful trace datum is reductive.
* `TauCeti.exists_ne_zero_forall_reductive_baseChange`: reductivity spreads out from the generic
  fibre.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1 and Corollary 3.1.11. The proof here
  replaces the deformation theory of tori used there by the trace form of a faithful representation.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

/-- A smooth connected affine group over a field, of any characteristic, is reductive as soon as it
carries a faithful trace datum. -/
theorem reductiveCommHopfAlgProperty.of_faithfulTraceDatum {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (D : FaithfulTraceDatum k H) : reductiveCommHopfAlgProperty k H := by
  -- The datum extends to the geometric fibre, whose coordinate algebra is `AlgebraicClosure k ⊗ H`
  -- by definition.
  obtain ⟨D'⟩ := D.nonempty_baseChange (AlgebraicClosure k)
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :=
    isReduced_of_smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)
  exact (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
    k H).mpr ⟨inferInstance, geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k H.obj,
      D'.unipotentRadicalDefiningIdeal_eq_augmentation⟩

section

variable {A : Type u} [CommRing A] [IsDomain A]

-- In the proofs below, `FiniteTypeCommHopfAlgCat.baseChange (K := R) H` is by definition the
-- coordinate algebra `R ⊗[A] H`, and properties are moved between the two forms by type ascription.
-- Instance search does not find the following directly on an iterated tensor product.
private theorem connectedSpace_primeSpectrum (B : Type*) [CommRing B] [IsDomain B] :
    ConnectedSpace (PrimeSpectrum B) :=
  inferInstance

/-- The geometric fibres of a smooth group scheme over a domain are reductive at all points outside
a hypersurface, if the generic fibre is reductive. -/
private theorem exists_ne_zero_forall_reductive_baseChange_aux (K : Type u) [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] (H : FiniteTypeCommHopfAlgCat.{u, u} A)
    [Algebra.Smooth A H]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type u) [Field k] [Algebra A k] [IsAlgClosed k],
      algebraMap A k a ≠ 0 →
        reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : FaithfulSMul A L := .trans A K L
  have hL : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
    (reductiveCommHopfAlgProperty L).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) A L H) (hH.baseChange (K := L))
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
    have := hL.smooth
    isReduced_of_smooth L _
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)) :=
    hL.geometricallyConnected.connectedSpace
  have : IsDomain (L ⊗[A] H) := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace L
    (FiniteTypeCommHopfAlgCat.baseChange (K := L) H).obj
  obtain ⟨a₁, ha₁, hdom⟩ := exists_ne_zero_forall_isDomain_tensorProduct (A := A) (B := H) L
  obtain ⟨D⟩ := FaithfulTraceDatum.nonempty_of_reductive hL
  obtain ⟨A', hA', ⟨D'⟩⟩ := D.exists_fg_nonempty
  have : Algebra.FiniteType A A' := A'.fg_iff_finiteType.mp hA'
  obtain ⟨a₂, ha₂, hlift⟩ := exists_ne_zero_forall_exists_algHom_apply_ne_zero (A := A) (B := A')
    (t := 1) one_ne_zero
  refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun k _ _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  obtain ⟨q, -⟩ := hlift (k := k) (right_ne_zero_of_mul hk)
  algebraize [q.toRingHom]
  have : IsScalarTower A A' k := .of_algHom q
  let e := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := A') A k H
  refine (reductiveCommHopfAlgProperty k).prop_of_iso e ?_
  have := hdom k (left_ne_zero_of_mul hk)
  let e' := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv A A' H k
  have : IsDomain (k ⊗[A'] (A' ⊗[A] H)) := e'.toMulEquiv.isDomain _
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.baseChange (K := k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := A') H)) :=
    inferInstanceAs (Algebra.Smooth k (k ⊗[A'] (A' ⊗[A] H)))
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := A') H))) :=
    connectedSpace_primeSpectrum (k ⊗[A'] (A' ⊗[A] H))
  obtain ⟨D''⟩ := D'.nonempty_baseChange k
  exact .of_faithfulTraceDatum D''

/-- **Reductivity spreads out from the generic fibre.** Let `A` be a domain with fraction field `K`
of characteristic zero, and let `H` be a commutative Hopf algebra of finite type over `A` whose
generic fibre `K ⊗[A] H` is reductive. For some nonzero `a : A`, the base change `B ⊗[A] H` is a
reductive group scheme over every `A`-algebra `B` in which `a` is a unit, for instance over
`A[1/a]`. -/
theorem exists_ne_zero_forall_reductive_baseChange (K : Type u) [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] (H : FiniteTypeCommHopfAlgCat.{u, u} A)
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      reductiveCommHopfAlgPropertyOver B (FiniteTypeCommHopfAlgCat.baseChange (K := B) H) := by
  have : Algebra.Smooth K (K ⊗[A] H) := hH.smooth
  obtain ⟨r, hr, hsm⟩ := exists_ne_zero_forall_smooth_tensorProduct A H K
  -- After inverting `r` the group is smooth, and the fibres can be treated over `A₁ = A[1/r]`.
  let A₁ := Localization.Away r
  have hr' : Submonoid.powers r ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hr
  have : IsDomain A₁ := IsLocalization.isDomain_localization hr'
  let : Algebra A₁ K := IsLocalization.localizationAlgebraOfSubmonoidLe A₁ K _ _ hr'
  have : IsScalarTower A A₁ K := IsLocalization.localization_isScalarTower_of_submonoid_le ..
  have : IsFractionRing A₁ K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (.powers r) A₁ K
  have hu : IsUnit (algebraMap A A₁ r) := IsLocalization.Away.algebraMap_isUnit r
  have : Algebra.Smooth A₁ (FiniteTypeCommHopfAlgCat.baseChange (K := A₁) H) := hsm A₁ hu
  obtain ⟨a₁, ha₁, hfib⟩ := exists_ne_zero_forall_reductive_baseChange_aux K
    (FiniteTypeCommHopfAlgCat.baseChange (K := A₁) H)
    ((reductiveCommHopfAlgProperty K).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := A₁) A K H).symm hH)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r a₁
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero ha₁ (hu.pow n).ne_zero ha
  refine ⟨r * a, mul_ne_zero hr ha0, fun B _ _ hB ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hB
  refine (reductiveCommHopfAlgPropertyOver_iff B _).mpr ⟨hsm B hB.1, fun k _ _ _ ↦ ?_⟩
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B k := .of_algebraMap_eq fun _ ↦ rfl
  have hk (x : A) (hx : IsUnit (algebraMap A B x)) : IsUnit (algebraMap A k x) := by
    rw [IsScalarTower.algebraMap_apply A B k]
    exact hx.map _
  let : Algebra A₁ k := (IsLocalization.Away.lift r (hk r hB.1)).toAlgebra
  have : IsScalarTower A A₁ k := .of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq r (hk r hB.1) x).symm
  refine (reductiveCommHopfAlgProperty k).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := A₁) A k H ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := B) A k H).symm) (hfib k fun h ↦ ?_)
  have h' := congrArg (algebraMap A₁ k) ha
  rw [map_mul, h, zero_mul, ← IsScalarTower.algebraMap_apply] at h'
  exact (hk a hB.2).ne_zero h'.symm

end

end TauCeti
