/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Invariant.Galois
import TauCeti.RingTheory.Invariant.Profinite.Basic
import TauCeti.RingTheory.Invariant.Profinite.Inertia

/-!
# Inertia and decomposition in possibly infinite Galois extensions

For an algebraic extension, the ring of integers is the integral closure of `ℤ`, even when the
top field has infinite degree. A prime of that ring defines decomposition and inertia subgroups
of the Galois group by the usual ideal stabilizer and residue action. These subgroups are closed
in the Krull topology. Restriction to any normal intermediate extension maps both subgroups
onto the corresponding subgroups of the contracted prime.

In a tower, restricting scalars identifies the upper inertia group with the intersection of the
original inertia group and the subgroup fixing the intermediate field. Over a number field,
triviality and totality of inertia can be checked in all finite Galois subextensions. In the
latter case the ramification index equals the field degree, so the fundamental identity gives
one prime above the base prime and residue degree one. Both properties descend to arbitrary
finite intermediate fields by multiplicativity of ramification indices. Since the primes above
a fixed base prime are conjugate, these tests are independent of the choice of prime upstairs.

## Main results

* `Ideal.isClosed_inertia_ringOfIntegers`, `Ideal.isClosed_stabilizer_ringOfIntegers`:
  inertia and decomposition subgroups are closed in the Krull topology.
* `NumberField.map_inertia_restrictNormalHom`, `NumberField.map_stabilizer_restrictNormalHom`:
  restriction maps inertia and decomposition onto the corresponding subgroups at the contraction.
* `NumberField.map_inertia_restrictScalarsHom`, `NumberField.map_stabilizer_restrictScalarsHom`:
  the upper groups in a tower are intersections with the subgroup fixing the middle field.
* `Ideal.inertia_eq_bot_iff_forall_isUnramifiedAt`,
  `Ideal.inertia_eq_top_iff_forall_ramificationIdx_eq_finrank`: finite-level characterizations
  of trivial and full inertia.
* `Ideal.isUnramifiedAt_under_of_inertia_eq_bot`,
  `Ideal.ramificationIdx_under_eq_finrank_of_inertia_eq_top`: the corresponding consequences for
  arbitrary finite intermediate fields.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9.
* R. Sharifi, *Iwasawa Theory*, §3.1.
-/

public section

open scoped NumberField Pointwise
open MulAction

namespace NumberField.RingOfIntegers

/-- Taking rings of integers commutes with taking invariants in an extension of fields. -/
theorem isInvariant {M L G : Type*} [Field M] [Field L] [Algebra M L] [Group G]
    [MulSemiringAction G L] [Algebra.IsInvariant M L G] :
    Algebra.IsInvariant (𝓞 M) (𝓞 L) G where
  isInvariant x hx := by
    obtain ⟨y, hy⟩ := Algebra.IsInvariant.isInvariant (A := M) (G := G) (x : L) fun g ↦ by
      simpa only [coe_smul'] using congrArg (fun z : 𝓞 L ↦ (z : L)) (hx g)
    have hyint : IsIntegral ℤ y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ M L)
        (FaithfulSMul.algebraMap_injective M L)).mp (hy ▸ x.isIntegral_coe)
    exact ⟨⟨y, hyint⟩, RingOfIntegers.ext hy⟩

/-- The Galois action on the ring of integers of an algebraic extension is continuous for the
Krull topology on the Galois group and the discrete topology on the ring of integers. -/
theorem continuousSMul_of_isAlgebraic (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [TopologicalSpace (𝓞 L)] [DiscreteTopology (𝓞 L)] :
    ContinuousSMul (L ≃ₐ[K] L) (𝓞 L) := by
  -- Register the given topology on the integral-closure type underlying the ring of integers.
  let _ : TopologicalSpace (integralClosure ℤ L) := ‹TopologicalSpace (𝓞 L)›
  have : DiscreteTopology (integralClosure ℤ L) := ‹DiscreteTopology (𝓞 L)›
  exact TauCeti.InfiniteGalois.continuousSMul_integralClosure ℤ K L

end NumberField.RingOfIntegers

namespace Ideal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Inertia at an ideal of the ring of integers of an algebraic extension is Krull closed. -/
theorem isClosed_inertia_ringOfIntegers [Algebra.IsAlgebraic K L] (Q : Ideal (𝓞 L)) :
    IsClosed (Q.inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := NumberField.RingOfIntegers.continuousSMul_of_isAlgebraic K L
  exact Q.isClosed_inertia

/-- Decomposition at an ideal of the ring of integers of an algebraic extension is Krull closed. -/
theorem isClosed_stabilizer_ringOfIntegers [Algebra.IsAlgebraic K L] (Q : Ideal (𝓞 L)) :
    IsClosed (stabilizer (L ≃ₐ[K] L) Q : Set (L ≃ₐ[K] L)) := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := NumberField.RingOfIntegers.continuousSMul_of_isAlgebraic K L
  exact Q.isClosed_stabilizer

end Ideal

namespace NumberField

section Tower

variable {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
  [Algebra K L] [IsScalarTower K M L]

/-- The upper inertia group maps under scalar restriction onto the intersection of the original
inertia group with the subgroup fixing the intermediate field. -/
theorem map_inertia_restrictScalarsHom (Q : Ideal (𝓞 L)) :
    (Q.inertia (L ≃ₐ[M] L)).map (AlgEquiv.restrictScalarsHom K) =
      Q.inertia (L ≃ₐ[K] L) ⊓ (AlgEquiv.restrictScalarsHom K :
        (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range := by
  rw [inf_comm, ← Subgroup.map_comap_eq]
  -- Both actions on the ring of integers evaluate the same underlying field automorphism.
  congr 1

/-- The upper decomposition group maps under scalar restriction onto the intersection of the
original decomposition group with the subgroup fixing the intermediate field. -/
theorem map_stabilizer_restrictScalarsHom (Q : Ideal (𝓞 L)) :
    (stabilizer (L ≃ₐ[M] L) Q).map (AlgEquiv.restrictScalarsHom K) =
      stabilizer (L ≃ₐ[K] L) Q ⊓ (AlgEquiv.restrictScalarsHom K :
        (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range := by
  rw [inf_comm, ← Subgroup.map_comap_eq]
  -- Scalar restriction leaves the action on ideals definitionally unchanged.
  congr 1

variable [Normal K M] [IsGalois K L]

/-- Restriction to a normal intermediate extension takes inertia onto inertia, including when
the upper field or the intermediate field has infinite degree. -/
theorem map_inertia_restrictNormalHom (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (Q.inertia (L ≃ₐ[K] L)).map (AlgEquiv.restrictNormalHom M) =
      (Q.under (𝓞 M)).inertia (M ≃ₐ[K] M) := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let H := (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (isCompact_range (AlgEquiv.continuous_restrictScalarsHom K M L))
  have : IsGaloisGroup H M L := IsGaloisGroup.range_restrictScalarsHom K M L
  have : Algebra.IsInvariant (𝓞 M) (𝓞 L) H :=
    ⟨fun x hx ↦ (RingOfIntegers.isInvariant (M := M) (L := L) (G := H)).isInvariant x hx⟩
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := RingOfIntegers.continuousSMul_of_isAlgebraic K L
  have : Q.LiesOver (Q.under (𝓞 M)) := ⟨rfl⟩
  exact Ideal.map_inertia_of_surjective_of_profinite _ H (Q.under (𝓞 M)) Q
    (AlgEquiv.restrictNormalHom_surjective L)
    (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K M L).le
    algebraMap_restrictNormal_smul

/-- Restriction to a normal intermediate extension takes decomposition onto decomposition,
including when the upper field or the intermediate field has infinite degree. -/
theorem map_stabilizer_restrictNormalHom (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (stabilizer (L ≃ₐ[K] L) Q).map (AlgEquiv.restrictNormalHom M) =
      stabilizer (M ≃ₐ[K] M) (Q.under (𝓞 M)) := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let H := (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (isCompact_range (AlgEquiv.continuous_restrictScalarsHom K M L))
  have : IsGaloisGroup H M L := IsGaloisGroup.range_restrictScalarsHom K M L
  have : Algebra.IsInvariant (𝓞 M) (𝓞 L) H :=
    ⟨fun x hx ↦ (RingOfIntegers.isInvariant (M := M) (L := L) (G := H)).isInvariant x hx⟩
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := RingOfIntegers.continuousSMul_of_isAlgebraic K L
  have : Q.LiesOver (Q.under (𝓞 M)) := ⟨rfl⟩
  exact Ideal.map_stabilizer_of_surjective_of_profinite _ H (Q.under (𝓞 M)) Q
    (AlgEquiv.restrictNormalHom_surjective L)
    (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K M L).le
    algebraMap_restrictNormal_smul

end Tower

end NumberField

namespace Ideal

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Primes of the ring of integers of a possibly infinite Galois extension lying above the same
prime are conjugate. Thus inertia and decomposition at different choices of prime above a fixed
base prime are conjugate by `Ideal.inertia_smul` and
`MulAction.stabilizer_smul_eq_stabilizer_map_conj`. -/
theorem exists_smul_eq_of_under_eq_ringOfIntegers (P Q : Ideal (𝓞 L)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) : ∃ σ : L ≃ₐ[K] L, Q = σ • P := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := NumberField.RingOfIntegers.continuousSMul_of_isAlgebraic K L
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) :=
    NumberField.RingOfIntegers.isInvariant
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

/-- At a prime of a finite Galois extension of number fields, the full Galois group is inertia
exactly when the ramification index equals the extension degree. -/
theorem inertia_eq_top_iff_ramificationIdx_eq_finrank [NumberField L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊤ ↔ Q.ramificationIdx (𝓞 K) = Module.finrank K L := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite _ K L
  rw [← Q.card_inertia_eq_ramificationIdx (𝓞 K) (L ≃ₐ[K] L)]
  rw [← IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L, Subgroup.card_eq_iff_eq_top]

variable [NumberField K]

/-- For a chosen prime of a possibly infinite Galois extension of a number field, inertia is
trivial exactly when the contracted prime is unramified in every finite Galois subextension. -/
theorem inertia_eq_bot_iff_forall_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊥ ↔ ∀ E : FiniteGaloisIntermediateField K L,
      Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E)) := by
  constructor
  · intro h E
    have : NumberField E := NumberField.of_module_finite K E
    have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot,
      ← NumberField.map_inertia_restrictNormalHom Q, h, Subgroup.map_bot]
  · intro h
    apply eq_bot_iff.mpr
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    refine TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun E ↦ ?_
    have : NumberField E := NumberField.of_module_finite K E
    have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
    have hE := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K) (Q.under (𝓞 E))).mp (h E)
    rw [← NumberField.map_inertia_restrictNormalHom Q] at hE
    exact Subgroup.mem_bot.mp (hE ▸ Subgroup.mem_map_of_mem (AlgEquiv.restrictNormalHom E) hσ)

/-- A chosen prime of an infinite Galois extension of a number field is totally ramified at every
finite Galois level exactly when its inertia is the full Galois group. The same criterion applies
above any finite intermediate base. -/
theorem inertia_eq_top_iff_forall_ramificationIdx_eq_finrank (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊤ ↔ ∀ E : FiniteGaloisIntermediateField K L,
      (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E := by
  constructor
  · intro h E
    have : NumberField E := NumberField.of_module_finite K E
    have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
    rw [← Ideal.inertia_eq_top_iff_ramificationIdx_eq_finrank,
      ← NumberField.map_inertia_restrictNormalHom Q, h,
      Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective L)]
  · intro h
    apply eq_top_iff.mpr
    intro σ _
    refine (Q.inertia (L ≃ₐ[K] L)).topologicalClosure_minimal le_rfl
      (Q.isClosed_inertia_ringOfIntegers (K := K)) ?_
    refine TauCeti.mem_topologicalClosure_iff_forall_restrictNormalHom.mpr fun E ↦ ?_
    have : NumberField E := NumberField.of_module_finite K E
    have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
    rw [NumberField.map_inertia_restrictNormalHom Q,
      (Ideal.inertia_eq_top_iff_ramificationIdx_eq_finrank _).mpr (h E)]
    exact Subgroup.mem_top _

/-- Full inertia implies total ramification at the contracted prime even in a finite intermediate
field which is not normal. Pass to its finite Galois normal closure and use multiplicativity of
ramification indices and extension degrees. -/
theorem ramificationIdx_under_eq_finrank_of_inertia_eq_top (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hQ : Q.inertia (L ≃ₐ[K] L) = ⊤) (E : IntermediateField K L) [FiniteDimensional K E] :
    (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E := by
  let F := FiniteGaloisIntermediateField.normalClosure K E
  let _ : Algebra E F := (IntermediateField.inclusion
    (FiniteGaloisIntermediateField.le_normalClosure K E)).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField F := NumberField.of_module_finite K F
  have : (Q.under (𝓞 F)).IsPrime := ‹Q.IsPrime›.comap _
  have hF := (Q.inertia_eq_top_iff_forall_ramificationIdx_eq_finrank.mp hQ) F
  have hE := ((Q.under (𝓞 F)).ramificationIdx_eq_finrank_iff_tower (K := K) (E := E)).mp hF
  simpa only [Ideal.under_under] using hE.1

/-- Trivial inertia implies unramifiedness at the contracted prime even in a finite intermediate
field which is not normal. -/
theorem isUnramifiedAt_under_of_inertia_eq_bot (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hQ : Q.inertia (L ≃ₐ[K] L) = ⊥) (E : IntermediateField K L) [FiniteDimensional K E] :
    Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E)) := by
  let F := FiniteGaloisIntermediateField.normalClosure K E
  let _ : Algebra E F := (IntermediateField.inclusion
    (FiniteGaloisIntermediateField.le_normalClosure K E)).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField F := NumberField.of_module_finite K F
  have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
  have : (Q.under (𝓞 F)).IsPrime := ‹Q.IsPrime›.comap _
  have : (Q.under (𝓞 F)).LiesOver ((Q.under (𝓞 F)).under (𝓞 E)) := ⟨rfl⟩
  have hF := Q.inertia_eq_bot_iff_forall_isUnramifiedAt.mp hQ F
  rw [← Ideal.ramificationIdx_eq_one_iff, Ideal.ramificationIdx_tower
    (R := 𝓞 K) ((Q.under (𝓞 F)).under (𝓞 E)) (Q.under (𝓞 F)), mul_eq_one] at hF
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.under_under (B := 𝓞 F) Q]
  exact hF.1

end Ideal
