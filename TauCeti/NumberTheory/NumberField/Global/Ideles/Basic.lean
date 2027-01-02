/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

import TauCeti.Algebra.Group.Units.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Basic API for ideles

This file records the relation between Mathlib's diagonal embeddings into the idele group and the
adele ring. When the adele ring is nontrivial, `NumberField.IdeleGroup.principalSubgroupEquiv`
identifies the units of the fraction field with the principal ideles. Membership in this subgroup
can be tested on the underlying adele.

It also defines the finite component `NumberField.IdeleGroup.toFiniteIdele` of an idele, a unit of
the finite adele ring, and the idele `NumberField.IdeleGroup.ofFiniteIdele` with a given finite
component and trivial infinite components, and its counterpart
`NumberField.IdeleGroup.ofInfiniteIdele` with a given infinite component and trivial finite
components. The continuous map `TauCeti.GlobalNumberFields.integralUnitIdele` extends
an integral adelic unit by one at infinity. The finite component connects ideles to the
finite-idele theory of fractional ideals: on a principal idele the finite component is the
principal finite idele of the same element. The infinite component, read in the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, is the homomorphism `NumberField.IdeleGroup.toMixedUnits`; multiplication by it
is the `ℝ`-linear automorphism `TauCeti.GlobalNumberFields.mixedSpaceMulIdele` of the mixed space,
and `TauCeti.GlobalNumberFields.continuousAddEquivMixedSpace_mul` says that reading infinite adeles
in the mixed space turns multiplication by the infinite component of an idele into it.
Through the mixed space, the infinite ideles `K_∞ˣ` are isomorphic as topological groups to the
product `(ℝˣ)^{r₁} × (ℂˣ)^{r₂}` of real and complex units
(`TauCeti.GlobalNumberFields.infiniteIdeleContinuousMulEquiv`).

The coordinate maps `IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord` and
`NumberField.InfinitePlace.ideleInfiniteCoord` read the local units of an idele.
`NumberField.IdeleGroup.ext` determines an idele by equality of all these coordinates. The
constructor `TauCeti.GlobalNumberFields.ideleOfUnits` assembles local units that are integral units
at almost every finite place; `TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits` and
`TauCeti.GlobalNumberFields.ideleInfiniteCoord_ideleOfUnits` recover those units.

The embeddings of the units of the completions, at the infinite and at the finite places, into
the idele group and the idele class group are continuous, and so are `toFiniteIdele`,
`ofFiniteIdele` and `ofInfiniteIdele`. The bundled map `NumberField.IdeleClassGroup.ofFiniteIdele`
sends a finite idele to its class after adjoining the trivial infinite component. For `x ∈ Kˣ`,
`NumberField.IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map` identifies the product of the
infinite and finite ideles with components `x` as the principal idele of `x`, and
`NumberField.IdeleClassGroup.coe_ofInfiniteIdele_map_mul_coe_ofFiniteIdele_map` says its idele
class is trivial. For a number field, an idele is determined by its class and its infinite part
(`NumberField.IdeleGroup.eq_of_mk_eq_of_fst_eq`), so the units of a finite completion embed in the
idele class group (`NumberField.IdeleClassGroup.ofAdicCompletion_injective`). If there
are finite places, an idele is also determined by its class and its finite component
(`NumberField.IdeleGroup.eq_of_mk_eq_of_toFiniteIdele_eq`).

Finally, `NumberField.IdeleGroup.localUnitsEquiv` identifies the idele group, with its units
topology, with the product of the unit groups `K_wˣ` at the infinite places and the restricted
product of the unit groups `K_vˣ` at the finite places with respect to the local integral units
`𝒪_vˣ`, as topological groups. Its coordinates are the coordinate maps above, which are therefore
continuous, and its inverse is `TauCeti.GlobalNumberFields.ideleOfUnits`. This is the classical
description of the idele group as a restricted product over all places, and it shows that the
units topology of the adele ring is the restricted-product topology of the local unit groups.

This topology need not be the subspace topology of the adele ring: when `R` has infinitely many
height-one primes, `NumberField.IdeleGroup.not_isEmbedding_val` shows that the inclusion of the
ideles into the adeles is not an embedding. There are ideles arbitrarily close to `0` in the adele
ring (`NumberField.AdeleRing.zero_mem_closure_setOf_isUnit`).

The idele `TauCeti.GlobalNumberFields.twoInf` is `2` at the infinite places and `1` at the finite
places. Its projection and norm lemmas describe dyadic scaling of arbitrary adeles.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* A. Weil, *Basic Number Theory*, Chapter IV, §3.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace NumberField.IdeleGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The diagonal embedding of field units is injective when the adele ring is nontrivial. -/
theorem unitEmbedding_injective [Nontrivial (AdeleRing R K)] :
    Function.Injective (unitEmbedding R K) :=
  Units.map_injective (algebraMap K (AdeleRing R K)).injective

/-- The diagonal embedding identifies field units with the group of principal ideles. -/
def principalSubgroupEquiv [Nontrivial (AdeleRing R K)] : Kˣ ≃* principalSubgroup R K :=
  MonoidHom.ofInjective (unitEmbedding_injective R K)

/-- The equivalence with principal ideles acts by the diagonal embedding. -/
@[simp]
theorem coe_principalSubgroupEquiv_apply [Nontrivial (AdeleRing R K)] (u : Kˣ) :
    (principalSubgroupEquiv R K u : IdeleGroup R K) = unitEmbedding R K u :=
  MonoidHom.ofInjective_apply (unitEmbedding_injective R K)

variable {R K} in
/-- The group of principal ideles is countable when the fraction field is countable. -/
instance instCountablePrincipalSubgroup [Countable K] : Countable (principalSubgroup R K) :=
  (Set.countable_range (unitEmbedding R K)).to_subtype

/-- An idele is principal exactly when its underlying adele lies in the diagonal copy of the
fraction field. -/
-- This is intentionally not a simp lemma: Mathlib's `MonoidHom.mem_range` is already `simp`, so it
-- rewrites this left-hand side to an existential over `unitEmbedding` and the simp-normal-form
-- linter rejects the membership form.
theorem mem_principalSubgroup_iff (x : IdeleGroup R K) :
    x ∈ principalSubgroup R K ↔
      (x : AdeleRing R K) ∈ AdeleRing.principalSubgroup R K := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (val_unitEmbedding_apply R K y).symm⟩
  · rintro ⟨y, hy⟩
    by_cases hA : Nontrivial (AdeleRing R K)
    · let _ := hA
      have hy0 : y ≠ 0 := by
        intro hyzero
        subst y
        exact x.ne_zero (by simpa using hy.symm)
      refine ⟨Units.mk0 y hy0, Units.ext ?_⟩
      simpa only [val_unitEmbedding_apply, Units.val_mk0] using hy
    · have _ : Subsingleton (AdeleRing R K) := not_nontrivial_iff_subsingleton.mp hA
      exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩

/-- The finite component of an idele, a unit of the finite adele ring (a *finite idele*). -/
def toFiniteIdele : IdeleGroup R K →* (FiniteAdeleRing R K)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))

@[simp]
theorem coe_toFiniteIdele (x : IdeleGroup R K) :
    (toFiniteIdele R K x : FiniteAdeleRing R K) = (x : AdeleRing R K).2 :=
  (rfl)

/-- The finite component of a principal idele is the principal finite idele of the same
element. -/
@[simp]
theorem toFiniteIdele_unitEmbedding (x : Kˣ) :
    toFiniteIdele R K (unitEmbedding R K x) = FiniteAdeleRing.unitEmbedding R K x :=
  Units.ext (rfl)

/-- The infinite component of an idele, read as a unit of the mixed space `ℝ^{r₁} × ℂ^{r₂}`
through `InfiniteAdeleRing.ringEquiv_mixedSpace`. -/
def toMixedUnits : IdeleGroup R K →* (mixedEmbedding.mixedSpace K)ˣ :=
  Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace K).toMonoidHom.comp
    (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)))

@[simp]
theorem coe_toMixedUnits (x : IdeleGroup R K) :
    (toMixedUnits R K x : mixedEmbedding.mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (x : AdeleRing R K).1 :=
  (rfl)

/-- The idele with the given finite component and all infinite components equal to `1`. -/
def ofFiniteIdele : (FiniteAdeleRing R K)ˣ →* IdeleGroup R K :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing R K))

@[simp]
theorem coe_ofFiniteIdele (a : (FiniteAdeleRing R K)ˣ) :
    (ofFiniteIdele R K a : AdeleRing R K) =
      ((1 : InfiniteAdeleRing K), (a : FiniteAdeleRing R K)) :=
  (rfl)

/-- The finite component of `ofFiniteIdele R K a` is `a`. -/
@[simp]
theorem toFiniteIdele_ofFiniteIdele (a : (FiniteAdeleRing R K)ˣ) :
    toFiniteIdele R K (ofFiniteIdele R K a) = a :=
  Units.ext (rfl)

/-- The idele with the given infinite component and all finite components equal to `1`. -/
def ofInfiniteIdele : (InfiniteAdeleRing K)ˣ →* IdeleGroup R K :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing R K))

@[simp]
theorem coe_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    (ofInfiniteIdele R K a : AdeleRing R K) =
      ((a : InfiniteAdeleRing K), (1 : FiniteAdeleRing R K)) :=
  (rfl)

/-- The finite component of `ofInfiniteIdele R K a` is trivial. -/
@[simp]
theorem toFiniteIdele_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    toFiniteIdele R K (ofInfiniteIdele R K a) = 1 :=
  Units.ext (rfl)

/-- For `x ∈ Kˣ`, the idele with infinite component `x` and finite component `x` is the principal
idele of `x`. -/
theorem ofInfiniteIdele_map_mul_ofFiniteIdele_map (x : Kˣ) :
    ofInfiniteIdele R K (Units.map (algebraMap K (InfiniteAdeleRing K) : K →* _) x) *
      ofFiniteIdele R K (Units.map (algebraMap K (FiniteAdeleRing R K) : K →* _) x) =
      unitEmbedding R K x :=
  Units.ext (Prod.ext (by simp) (by simp))

variable {R K} in
/-- An idele is the product of the idele with its infinite components and trivial finite
components and the idele with its finite components and trivial infinite components. -/
theorem prodUnits_symm_eq_ofInfiniteIdele_mul_ofFiniteIdele
    (p : (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing R K)ˣ) :
    (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm p =
      ofInfiniteIdele R K p.1 * ofFiniteIdele R K p.2 :=
  Units.ext (Prod.ext (by simp [ContinuousMulEquiv.val_prodUnits_symm_apply])
    (by simp [ContinuousMulEquiv.val_prodUnits_symm_apply]))

/-- The finite component of an idele concentrated at an infinite place is trivial. -/
@[simp]
theorem toFiniteIdele_ofCompletion (w : NumberField.InfinitePlace K) (u : w.Completionˣ) :
    toFiniteIdele R K (ofCompletion R K w u) = 1 :=
  Units.ext (rfl)

/-- The embedding of the units of the completion at an infinite place into the idele group is
continuous. -/
@[continuity, fun_prop]
theorem continuous_ofCompletion (w : NumberField.InfinitePlace K) :
    Continuous (ofCompletion R K w) :=
  (AdeleRing.continuous_ofCompletion R K w).units_map _

/-- The embedding of the units of the completion at a finite place into the idele group is
continuous. -/
@[continuity, fun_prop]
theorem continuous_ofAdicCompletion (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletion R K v) :=
  (AdeleRing.continuous_ofAdicCompletion R K v).units_map _

/-- The finite component of an idele depends continuously on the idele. -/
@[continuity, fun_prop]
theorem continuous_toFiniteIdele : Continuous (toFiniteIdele R K) :=
  continuous_snd.units_map _

/-- The idele with a given finite component and trivial infinite components depends continuously
on the finite component. -/
@[continuity, fun_prop]
theorem continuous_ofFiniteIdele : Continuous (ofFiniteIdele R K) :=
  (continuous_const.prodMk continuous_id).units_map _

/-- The idele with a given infinite component and trivial finite components depends continuously
on the infinite component. -/
@[continuity, fun_prop]
theorem continuous_ofInfiniteIdele : Continuous (ofInfiniteIdele R K) :=
  (continuous_id.prodMk continuous_const).units_map _

end NumberField.IdeleGroup

namespace TauCeti.GlobalNumberFields

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDedekindDomain.FiniteAdeleRing

variable (R K) in
/-- An integral adelic unit viewed as an idele with infinite component one. -/
def integralUnitIdele :
    (integralAdeles R K)ˣ →* IdeleGroup R K :=
  (IdeleGroup.ofFiniteIdele R K).comp
    (Units.map ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K))

/-- The integral unit idele factors through the inclusion into the finite ideles. -/
theorem integralUnitIdele_apply (x : (integralAdeles R K)ˣ) :
    integralUnitIdele R K x = IdeleGroup.ofFiniteIdele R K
      (Units.map ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K) x) :=
  MonoidHom.comp_apply _ _ _

/-- Extending an integral adelic unit by one at infinity is continuous. -/
@[continuity, fun_prop]
theorem continuous_integralUnitIdele : Continuous (integralUnitIdele R K) :=
  (IdeleGroup.continuous_ofFiniteIdele R K).comp
    (continuous_subtypeVal.units_map
      ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K))

@[simp]
theorem toFiniteIdele_integralUnitIdele (x : (integralAdeles R K)ˣ) :
    IdeleGroup.toFiniteIdele R K (integralUnitIdele R K x) =
      Units.map ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K) x := by
  rw [integralUnitIdele_apply, IdeleGroup.toFiniteIdele_ofFiniteIdele]

/-- An integral adelic unit is determined by its image in the idele group. -/
theorem integralUnitIdele_injective : Function.Injective (integralUnitIdele R K) :=
  (Function.LeftInverse.injective (IdeleGroup.toFiniteIdele_ofFiniteIdele R K)).comp
    (Units.map_injective Subtype.val_injective)

end TauCeti.GlobalNumberFields

namespace NumberField.IdeleClassGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The idele class group is commutative. This instance makes commutativity available to
instance search without unfolding the quotient abbreviation. -/
instance instIsMulCommutative : IsMulCommutative (IdeleClassGroup R K) :=
  ⟨⟨fun a b ↦ mul_comm a b⟩⟩

/-- The embedding of the units of the completion at an infinite place into the idele class group
is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofCompletion (w : NumberField.InfinitePlace K) :
    Continuous (ofCompletion R K w) :=
  continuous_quot_mk.comp (IdeleGroup.continuous_ofCompletion R K w)

/-- The embedding of the units of the completion at a finite place into the idele class group is
continuous. -/
@[continuity, fun_prop]
theorem continuous_ofAdicCompletion (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletion R K v) :=
  continuous_quot_mk.comp (IdeleGroup.continuous_ofAdicCompletion R K v)

/-- Send a finite idele to the class of the idele with infinite component `1`. -/
def ofFiniteIdele : (FiniteAdeleRing R K)ˣ →ₜ* IdeleClassGroup R K where
  toMonoidHom := (QuotientGroup.mk' _).comp (IdeleGroup.ofFiniteIdele R K)
  continuous_toFun := continuous_quot_mk.comp (IdeleGroup.continuous_ofFiniteIdele _ _)

/-- Take the class of a finite idele after adjoining the trivial infinite component. -/
@[simp] theorem ofFiniteIdele_apply (a : (FiniteAdeleRing R K)ˣ) :
    ofFiniteIdele R K a = QuotientGroup.mk (IdeleGroup.ofFiniteIdele R K a) := (rfl)

/-- For `x ∈ Kˣ`, the idele class of the idele with infinite component `x` and finite component `x`
is trivial, so every character of the idele class group is `1` there. -/
theorem coe_ofInfiniteIdele_map_mul_coe_ofFiniteIdele_map (x : Kˣ) :
    (IdeleGroup.ofInfiniteIdele R K (Units.map (algebraMap K (InfiniteAdeleRing K) : K →* _) x) :
        IdeleClassGroup R K) *
      (IdeleGroup.ofFiniteIdele R K (Units.map (algebraMap K (FiniteAdeleRing R K) : K →* _) x) :
        IdeleClassGroup R K) = 1 := by
  rw [← QuotientGroup.mk_mul, IdeleGroup.ofInfiniteIdele_map_mul_ofFiniteIdele_map,
    QuotientGroup.eq_one_iff]
  exact MonoidHom.mem_range.2 ⟨x, rfl⟩

/-- Every principal idele has trivial image in the idele class group. -/
@[simp]
theorem mk_principal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (γ : IdeleGroup.principalSubgroup R K) :
    (QuotientGroup.mk (γ : IdeleGroup R K) : IdeleClassGroup R K) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr γ.property

variable {R K}

/-- If there are finite places, an idele is determined by its class and its finite part, because a
principal idele that is `1` at the finite places is `1`. -/
theorem _root_.NumberField.IdeleGroup.eq_of_mk_eq_of_toFiniteIdele_eq (hR : ¬IsField R)
    {a b : IdeleGroup R K} (h : (a : IdeleClassGroup R K) = b)
    (h' : IdeleGroup.toFiniteIdele R K a = IdeleGroup.toFiniteIdele R K b) : a = b := by
  obtain ⟨x, hx⟩ := QuotientGroup.eq_iff_div_mem.1 h
  have hx' := congrArg Units.val (congrArg (IdeleGroup.toFiniteIdele R K) hx)
  rw [map_div, h', div_self', IdeleGroup.toFiniteIdele_unitEmbedding] at hx'
  obtain rfl : x = 1 := Units.ext (FiniteAdeleRing.algebraMap_injective K hR (by simpa using hx'))
  rwa [map_one, eq_comm, div_eq_one] at hx

end NumberField.IdeleClassGroup

/-! ### Coordinates and assembly of an idele -/

section Coordinates

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- The coordinate of an idele at a finite place `v`, a unit of the `v`-adic completion. -/
def IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord (v : HeightOneSpectrum R) :
    IdeleGroup R K →* (v.adicCompletion K)ˣ :=
  Units.map <| (RestrictedProduct.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))

/-- The coordinate of an idele at an infinite place `w`, a unit of the completion at `w`. -/
def NumberField.InfinitePlace.ideleInfiniteCoord
    (w : InfinitePlace K) : IdeleGroup R K →* w.Completionˣ :=
  Units.map <| (Pi.evalMonoidHom _ w).comp
    (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord
    (v : HeightOneSpectrum R) (x : IdeleGroup R K) :
    (v.ideleFiniteCoord x : v.adicCompletion K) = (x : AdeleRing R K).2 v :=
  (rfl)

@[simp]
theorem NumberField.InfinitePlace.coe_ideleInfiniteCoord
    (w : InfinitePlace K) (x : IdeleGroup R K) :
    (w.ideleInfiniteCoord x : w.Completion) = (x : AdeleRing R K).1 w :=
  (rfl)

/-- **Ideles are determined by their coordinates**: two ideles with the same coordinate at every
infinite and finite place are equal. -/
@[ext]
theorem NumberField.IdeleGroup.ext {x y : IdeleGroup R K}
    (hinf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord x = w.ideleInfiniteCoord y)
    (hfin : ∀ v : HeightOneSpectrum R, v.ideleFiniteCoord x = v.ideleFiniteCoord y) : x = y := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext K fun v ↦ ?_))
  · have h := congrArg Units.val (hinf w)
    rwa [InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.coe_ideleInfiniteCoord] at h
  · have h := congrArg Units.val (hfin v)
    rwa [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord] at h

/-- An idele is determined by its class and its infinite part, because a principal idele that is `1`
at the infinite places is `1`. -/
theorem NumberField.IdeleGroup.eq_of_mk_eq_of_fst_eq [NumberField K] {a b : IdeleGroup R K}
    (h : (a : IdeleClassGroup R K) = b) (h' : (a : AdeleRing R K).1 = (b : AdeleRing R K).1) :
    a = b := by
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_iff_div_mem).1 h
  have hab : IdeleGroup.unitEmbedding R K x * b = a := by rw [hx, div_mul_cancel]
  -- The infinite part of `b` is a unit, so that of the principal idele `x` is `1`.
  have hb : IsUnit (b : AdeleRing R K).1 := b.isUnit.map (RingHom.fst _ _)
  have hxb : algebraMap K (InfiniteAdeleRing K) x * (b : AdeleRing R K).1 =
      (b : AdeleRing R K).1 := by
    rw [← AdeleRing.algebraMap_fst_def R, ← IdeleGroup.val_unitEmbedding_apply, ← Prod.fst_mul,
      ← Units.val_mul, hab, h']
  obtain rfl : x = 1 := Units.ext ((algebraMap K (InfiniteAdeleRing K)).injective
    ((hb.mul_eq_right.1 hxb).trans (map_one _).symm))
  rw [← hab, map_one, one_mul]

/-- **`K_vˣ` embeds in the idele class group**: a unit of `K_v` is determined by the class of the
idele concentrated at `v` with that component. -/
theorem NumberField.IdeleClassGroup.ofAdicCompletion_injective [NumberField K]
    (v : HeightOneSpectrum R) : Function.Injective (IdeleClassGroup.ofAdicCompletion R K v) := by
  intro u u' h
  simp only [IdeleClassGroup.ofAdicCompletion_apply] at h
  have h' := IdeleGroup.eq_of_mk_eq_of_fst_eq h
    (by simp only [IdeleGroup.val_ofAdicCompletion_apply])
  refine Units.ext ?_
  simpa only [IdeleGroup.val_ofAdicCompletion_apply, FiniteAdeleRing.ofAdicCompletion_apply_self]
    using congrArg (fun a : IdeleGroup R K ↦ (a : AdeleRing R K).2 v) h'

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain.FiniteAdeleRing

-- Evaluate this coordinate before expanding the coercion of a general idele.
/-- The finite coordinates of an integral unit idele are the original components. -/
@[simp high]
theorem coe_ideleFiniteCoord_integralUnitIdele (x : (integralAdeles R K)ˣ)
    (v : HeightOneSpectrum R) :
    (v.ideleFiniteCoord (integralUnitIdele R K x)).val =
      (x.val : FiniteAdeleRing R K) v := by
  simp [integralUnitIdele_apply, Units.coe_map]

/-- An integral unit idele has valuation one at every finite place. -/
@[simp↓]
theorem _root_.Units.valued_ideleFiniteCoord_integralUnitIdele_eq_one
    (u : (integralAdeles R K)ˣ) (v : HeightOneSpectrum R) :
    Valued.v (v.ideleFiniteCoord (integralUnitIdele R K u) : v.adicCompletion K) = 1 := by
  rw [coe_ideleFiniteCoord_integralUnitIdele, ← coe_integralProj_apply]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
    (u.isUnit.map (integralProj K v))

/-- An integral adelic unit contributes one at every infinite place. -/
@[simp]
theorem ideleInfiniteCoord_integralUnitIdele (x : (integralAdeles R K)ˣ)
    (w : InfinitePlace K) : w.ideleInfiniteCoord (integralUnitIdele R K x) = 1 := by
  apply Units.ext
  simp only [integralUnitIdele_apply, InfinitePlace.coe_ideleInfiniteCoord,
    IdeleGroup.coe_ofFiniteIdele, InfiniteAdeleRing.one_apply, Units.val_one]

/-- Assemble an idele from local units that are integral units at almost every finite place. -/
def ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units) :
    IdeleGroup R K :=
  MulEquiv.prodUnits.symm (MulEquiv.piUnits.symm zi, RestrictedProduct.mkUnit z hz)

/-- The finite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleFiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (v : HeightOneSpectrum R) : v.ideleFiniteCoord (ideleOfUnits zi z hz) = z v := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord]
  rfl

/-- The infinite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleInfiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (w : InfinitePlace K) : w.ideleInfiniteCoord (ideleOfUnits zi z hz) = zi w := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord]
  rfl

end TauCeti.GlobalNumberFields

end Coordinates

/-! ### The idele group as a restricted product of local unit groups -/

namespace NumberField.IdeleGroup

open scoped RestrictedProduct

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The idele group is the restricted product of the local unit groups**: the idele group, with
its units topology, is isomorphic as a topological group to the product of the unit groups `K_wˣ`
of the completions at the infinite places with the restricted product of the unit groups `K_vˣ`
at the finite places with respect to the local integral units `𝒪_vˣ`. -/
noncomputable def localUnitsEquiv :
    IdeleGroup R K ≃ₜ* (∀ w : InfinitePlace K, w.Completionˣ) ×
      Πʳ v : HeightOneSpectrum R,
        [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units] :=
  (ContinuousMulEquiv.prodUnits _ _).trans
    (ContinuousMulEquiv.piUnits.prodCongr (FiniteAdeleRing.unitsContinuousMulEquiv R K))

variable {R K}

/-- The infinite part of `NumberField.IdeleGroup.localUnitsEquiv` consists of the coordinates of
an idele at the infinite places. -/
@[simp]
theorem localUnitsEquiv_apply_fst (x : IdeleGroup R K) (w : InfinitePlace K) :
    (localUnitsEquiv R K x).1 w = w.ideleInfiniteCoord x := by
  rw [localUnitsEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply]
  exact Units.ext (rfl)

/-- The finite part of `NumberField.IdeleGroup.localUnitsEquiv` consists of the coordinates of an
idele at the finite places. -/
@[simp]
theorem localUnitsEquiv_apply_snd (x : IdeleGroup R K) (v : HeightOneSpectrum R) :
    (localUnitsEquiv R K x).2 v = v.ideleFiniteCoord x := by
  rw [localUnitsEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply]
  exact Units.ext (FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply _ v)

/-- The inverse of `NumberField.IdeleGroup.localUnitsEquiv` assembles an idele from its local
units, as `TauCeti.GlobalNumberFields.ideleOfUnits` does. -/
theorem localUnitsEquiv_symm_apply (zi : ∀ w : InfinitePlace K, w.Completionˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units) :
    (localUnitsEquiv R K).symm (zi, .mk z hz) = TauCeti.GlobalNumberFields.ideleOfUnits zi z hz :=
  NumberField.IdeleGroup.ext
    (fun w ↦ by
      rw [← localUnitsEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply,
        TauCeti.GlobalNumberFields.ideleInfiniteCoord_ideleOfUnits])
    (fun v ↦ by
      rw [← localUnitsEquiv_apply_snd, ContinuousMulEquiv.apply_symm_apply,
        TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits]
      exact RestrictedProduct.mk_apply _ _ z hz v)

end NumberField.IdeleGroup

section CoordinateContinuity

open NumberField.IdeleGroup

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- The coordinate of an idele at an infinite place is continuous. -/
@[continuity, fun_prop]
theorem NumberField.InfinitePlace.continuous_ideleInfiniteCoord (w : InfinitePlace K) :
    Continuous (w.ideleInfiniteCoord : IdeleGroup R K → w.Completionˣ) := by
  have : (w.ideleInfiniteCoord : IdeleGroup R K → w.Completionˣ) =
      fun x ↦ (localUnitsEquiv R K x).1 w := funext fun x ↦ (localUnitsEquiv_apply_fst x w).symm
  rw [this]
  exact (continuous_apply w).comp (continuous_fst.comp (localUnitsEquiv R K).continuous)

/-- The coordinate of an idele at a finite place is continuous. -/
@[continuity, fun_prop]
theorem IsDedekindDomain.HeightOneSpectrum.continuous_ideleFiniteCoord (v : HeightOneSpectrum R) :
    Continuous (v.ideleFiniteCoord : IdeleGroup R K → (v.adicCompletion K)ˣ) := by
  have : (v.ideleFiniteCoord : IdeleGroup R K → (v.adicCompletion K)ˣ) =
      fun x ↦ (localUnitsEquiv R K x).2 v := funext fun x ↦ (localUnitsEquiv_apply_snd x v).symm
  rw [this]
  exact (RestrictedProduct.continuous_eval v).comp
    (continuous_snd.comp (localUnitsEquiv R K).continuous)

end CoordinateContinuity

namespace NumberField.IdeleGroup

open Filter Topology

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The ideles do not carry the subspace topology of the adeles** when `R` has infinitely many
height-one primes, for instance for the ring of integers of a number field: the inclusion of the
idele group, with the units topology, into the adele ring is not an embedding. -/
theorem not_isEmbedding_val [Infinite (HeightOneSpectrum R)] :
    ¬IsEmbedding (Units.val : IdeleGroup R K → AdeleRing R K) := by
  intro h
  -- `ofFiniteIdele` is an embedding, since `toFiniteIdele` is a continuous left inverse
  have hof : IsEmbedding (ofFiniteIdele R K) :=
    Function.LeftInverse.isEmbedding (toFiniteIdele_ofFiniteIdele R K)
      (continuous_toFiniteIdele R K) (continuous_ofFiniteIdele R K)
  have hval : Units.val ∘ ofFiniteIdele R K =
      (fun a ↦ ((1 : InfiniteAdeleRing K), a)) ∘ Units.val :=
    funext fun a ↦ coe_ofFiniteIdele R K a
  exact FiniteAdeleRing.not_isEmbedding_val R K <|
    .of_comp Units.continuous_val (continuous_const.prodMk continuous_id) (hval ▸ h.comp hof)

/-- **There are ideles arbitrarily close to `0`** in the adele ring. -/
theorem _root_.NumberField.AdeleRing.zero_mem_closure_setOf_isUnit :
    (0 : AdeleRing R K) ∈ closure {x | IsUnit x} := by
  -- The infinite part is the limit of the scalars `1 / (n + 1)`.
  have hinf : (0 : InfiniteAdeleRing K) ∈ closure {x | IsUnit x} :=
    mem_closure_of_tendsto
      ((TauCeti.continuous_infiniteAdeleOfReal.tendsto' 0 0 (map_zero _)).comp
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (.of_forall fun n ↦
        (isUnit_iff_ne_zero.2 (by positivity)).map (TauCeti.infiniteAdeleOfReal K))
  -- The adele ring is by definition the product of the infinite and the finite adele rings, with
  -- the product topology, so the lemmas on products apply.
  have h : {x : AdeleRing R K | IsUnit x} =
      {x : InfiniteAdeleRing K | IsUnit x} ×ˢ {x : FiniteAdeleRing R K | IsUnit x} :=
    Set.ext fun _ ↦ Prod.isUnit_iff
  rw [h]
  exact closure_prod_eq.ge ⟨hinf, FiniteAdeleRing.zero_mem_closure_setOf_isUnit R K⟩

end NumberField.IdeleGroup

namespace TauCeti.GlobalNumberFields

open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

/-- The idele `2_∞` of a number field `K`: it is `2` at every infinite place and `1` at every
finite place. -/
noncomputable def twoInf : 𝔸[K]ˣ :=
  IdeleGroup.ofInfiniteIdele (𝓞 K) K
    (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom
      (Units.mk0 (2 : K) two_ne_zero))

variable {K}

/-- The integral powers of `2_∞` are `2 ^ k` at the infinite places and `1` at the finite
places. -/
@[simp]
theorem coe_twoInf_zpow (k : ℤ) :
    ((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) = (algebraMap K (InfiniteAdeleRing K) (2 ^ k), 1) := by
  rw [twoInf, ← map_zpow, IdeleGroup.coe_ofInfiniteIdele, ← map_zpow, Units.coe_map,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The idele `2_∞` is `2` at the infinite places and `1` at the finite places. -/
@[simp]
theorem coe_twoInf : ((twoInf K : 𝔸[K]ˣ) : 𝔸[K]) = (2, 1) := by
  rw [← zpow_one (twoInf K), coe_twoInf_zpow, zpow_one, map_ofNat]

/-- The inverses of the integral powers of `2_∞`, in the form `simp` reaches through
`zpow_neg`. -/
@[simp]
theorem coe_inv_twoInf_zpow (k : ℤ) :
    (((twoInf K ^ k)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) = (algebraMap K (InfiniteAdeleRing K) (2 ^ k)⁻¹, 1) := by
  rw [← zpow_neg, coe_twoInf_zpow, zpow_neg]

/-- The inverse of `2_∞` is `2⁻¹` at the infinite places and `1` at the finite places. -/
@[simp]
theorem coe_inv_twoInf :
    (((twoInf K)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) = (algebraMap K (InfiniteAdeleRing K) 2⁻¹, 1) := by
  rw [← zpow_neg_one, coe_twoInf_zpow, zpow_neg_one]

/-- The natural powers of `2_∞` are `2 ^ n` at the infinite places and `1` at the finite places.
It is not a `simp` lemma: `simp` first rewrites the left side with `Units.val_pow_eq_pow_val` and
`coe_twoInf` to `(2, 1) ^ n`. -/
theorem coe_twoInf_pow (n : ℕ) : ((twoInf K ^ n : 𝔸[K]ˣ) : 𝔸[K]) = (2 ^ n, 1) := by
  rw [Units.val_pow_eq_pow_val, coe_twoInf, Prod.pow_mk, one_pow]

/-- Multiplying an adele by a power of `2_∞` does not change its finite part. -/
theorem snd_twoInf_zpow_mul (k : ℤ) (a : 𝔸[K]) :
    (((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * a).2 = a.2 := by
  rw [coe_twoInf_zpow, Prod.snd_mul, one_mul]

/-- Multiplying an adele by `2_∞ ^ k` multiplies its norm at every infinite place by `2 ^ k`. -/
theorem norm_fst_twoInf_zpow_mul_apply (k : ℤ) (a : 𝔸[K]) (w : InfinitePlace K) :
    ‖(((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * a).1 w‖ = 2 ^ k * ‖a.1 w‖ := by
  have h2 : w 2 = 2 := by exact_mod_cast w.map_natCast 2
  rw [coe_twoInf_zpow, Prod.fst_mul, InfiniteAdeleRing.mul_apply, norm_mul,
    InfiniteAdeleRing.norm_algebraMap_apply, map_zpow₀, h2]

/-- Multiplying a diagonal adele by `2_∞ ^ k` multiplies its absolute value at every infinite
place by `2 ^ k`. -/
theorem norm_fst_twoInf_zpow_mul_algebraMap_apply (k : ℤ) (x : K) (w : InfinitePlace K) :
    ‖(((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] x).1 w‖ = 2 ^ k * w x := by
  rw [norm_fst_twoInf_zpow_mul_apply, AdeleRing.algebraMap_fst_def,
    InfiniteAdeleRing.norm_algebraMap_apply]

/-- The finite component of `2_∞` is trivial. Powers simplify using `map_zpow`. -/
@[simp]
theorem toFiniteIdele_twoInf : IdeleGroup.toFiniteIdele (𝓞 K) K (twoInf K) = 1 := by
  simp [twoInf]

/-- The finite component of `2_∞` is trivial, for the ring homomorphism `RingHom.snd`. This is the
form `simp` reaches when it maps a matrix with entries `2_∞` to the finite adeles. Powers simplify
using `map_zpow`. -/
@[simp]
theorem unitsMap_snd_twoInf :
    Units.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K] : InfiniteAdeleRing K × 𝔸ᶠ[K] →* 𝔸ᶠ[K])
      (twoInf K) = 1 := by
  ext1
  simp

/-- The coordinate of `2_∞` at every finite place is `1`. Powers simplify using `map_zpow`. -/
@[simp]
theorem _root_.IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_twoInf
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : v.ideleFiniteCoord (twoInf K) = 1 := by
  apply Units.ext
  rw [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord, coe_twoInf, Units.val_one]
  simp only [FiniteAdeleRing.one_apply]

/-- The coordinate of `2_∞` at an infinite place is the unit `2`. Powers simplify using
`map_zpow`. -/
@[simp]
theorem _root_.NumberField.InfinitePlace.ideleInfiniteCoord_twoInf (w : InfinitePlace K) :
    w.ideleInfiniteCoord (twoInf K) =
      Units.map (algebraMap K w.Completion).toMonoidHom (Units.mk0 (2 : K) two_ne_zero) := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord, coe_twoInf, Units.coe_map, Units.val_mk0,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_ofNat]
  simp only [InfiniteAdeleRing.ofNat_apply]

/-! ### Multiplication by the infinite component of an idele -/

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- Reading the infinite adeles in the mixed space turns multiplication by the infinite component
of an idele into multiplication by `IdeleGroup.toMixedUnits`. -/
theorem continuousAddEquivMixedSpace_mul (a : 𝔸[K]ˣ) (x : InfiniteAdeleRing K) :
    eMixed ((a : 𝔸[K]).1 * x) =
      (IdeleGroup.toMixedUnits (𝓞 K) K a : mixedEmbedding.mixedSpace K) * eMixed x := by
  rw [IdeleGroup.coe_toMixedUnits, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
    InfiniteAdeleRing.continuousAddEquivMixedSpace_apply, map_mul]

open scoped Classical in
/-- Multiplying an adele by `2_∞ ^ k` multiplies the norm of its infinite part, read in the mixed
space `ℝ^{r₁} × ℂ^{r₂}`, by `2 ^ k`. -/
theorem norm_continuousAddEquivMixedSpace_fst_twoInf_zpow_mul (k : ℤ) (a : 𝔸[K]) :
    ‖eMixed (((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * a).1‖ = 2 ^ k * ‖eMixed a.1‖ := by
  have h2 : mixedEmbedding K (2 ^ k) = (2 ^ k : ℝ) • 1 := by
    simpa using map_ratCast_smul (mixedEmbedding K) K ℝ (2 ^ k) 1
  have h : eMixed (((twoInf K ^ k : 𝔸[K]ˣ) : 𝔸[K]) * a).1 = (2 ^ k : ℝ) • eMixed a.1 := by
    rw [coe_twoInf_zpow, Prod.fst_mul, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
      InfiniteAdeleRing.continuousAddEquivMixedSpace_apply, map_mul,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, h2, smul_mul_assoc, one_mul]
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]

variable (K) in
/-- **Multiplication by the infinite component of an idele** on the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, as an `ℝ`-linear automorphism: `z ↦ u z`, with
`u = IdeleGroup.toMixedUnits (𝓞 K) K a`. -/
def mixedSpaceMulIdele (a : 𝔸[K]ˣ) :
    mixedEmbedding.mixedSpace K ≃L[ℝ] mixedEmbedding.mixedSpace K :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (IdeleGroup.toMixedUnits (𝓞 K) K a)

@[simp]
theorem mixedSpaceMulIdele_apply (a : 𝔸[K]ˣ) (z : mixedEmbedding.mixedSpace K) :
    mixedSpaceMulIdele K a z =
      (IdeleGroup.toMixedUnits (𝓞 K) K a : mixedEmbedding.mixedSpace K) * z := by
  simp [mixedSpaceMulIdele, Units.smul_def]

end TauCeti.GlobalNumberFields

/-! ### The infinite ideles as a product of real and complex units -/

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K]

/-- **The infinite ideles as a product of real and complex units**:
`K_∞ˣ ≃ₜ* (ℝˣ)^{r₁} × (ℂˣ)^{r₂}`, through the mixed space. -/
noncomputable def infiniteIdeleContinuousMulEquiv :
    (InfiniteAdeleRing K)ˣ ≃ₜ*
      ({w : InfinitePlace K // IsReal w} → ℝˣ) × ({w : InfinitePlace K // IsComplex w} → ℂˣ) :=
  (Units.mapContinuousMulEquiv (InfiniteAdeleRing.continuousMulEquivMixedSpace K)).trans
    ((ContinuousMulEquiv.prodUnits _ _).trans
      (ContinuousMulEquiv.piUnits.prodCongr ContinuousMulEquiv.piUnits))

variable {K}

/-- The real coordinates of `infiniteIdeleContinuousMulEquiv` are those of the mixed space. -/
@[simp]
theorem coe_infiniteIdeleContinuousMulEquiv_fst_apply (x : (InfiniteAdeleRing K)ˣ)
    (w : {w : InfinitePlace K // IsReal w}) :
    ((infiniteIdeleContinuousMulEquiv K x).1 w : ℝ) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x).1 w := by
  simp [infiniteIdeleContinuousMulEquiv]

/-- The complex coordinates of `infiniteIdeleContinuousMulEquiv` are those of the mixed space. -/
@[simp]
theorem coe_infiniteIdeleContinuousMulEquiv_snd_apply (x : (InfiniteAdeleRing K)ˣ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    ((infiniteIdeleContinuousMulEquiv K x).2 w : ℂ) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x).2 w := by
  simp [infiniteIdeleContinuousMulEquiv]

/-- The inverse of `infiniteIdeleContinuousMulEquiv` reads a family of real and complex units as
an infinite adele through the mixed space. -/
@[simp]
theorem coe_infiniteIdeleContinuousMulEquiv_symm_apply
    (y : ({w : InfinitePlace K // IsReal w} → ℝˣ) × ({w : InfinitePlace K // IsComplex w} → ℂˣ)) :
    ((infiniteIdeleContinuousMulEquiv K).symm y : InfiniteAdeleRing K) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
        (fun w ↦ (y.1 w : ℝ), fun w ↦ (y.2 w : ℂ)) := by
  simp [infiniteIdeleContinuousMulEquiv]

end TauCeti.GlobalNumberFields
