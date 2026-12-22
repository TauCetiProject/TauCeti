/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Galois
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Invariant.Profinite.Basic
import TauCeti.RingTheory.Invariant.Profinite.Inertia

/-!
# Inertia and decomposition in possibly infinite Galois extensions

For a field extension, the ring of integers is the integral closure of `ℤ`, even when the
top field has infinite degree. A prime of that ring defines decomposition and inertia subgroups
of the Galois group by the usual ideal stabilizer and residue action. These subgroups are closed
in the Krull topology. For a Galois extension, restriction to any normal intermediate extension
maps both subgroups onto the corresponding subgroups of the contracted prime.

In a tower, restricting scalars identifies the upper inertia group with the intersection of the
original inertia group and the subgroup fixing the intermediate field. Over a number field,
triviality and totality of inertia can be checked in all finite Galois subextensions. In the
latter case the ramification index equals the field degree. Total ramification descends to
arbitrary finite intermediate fields by multiplicativity of ramification indices, and
unramifiedness descends along `Ideal.LiesOver`.

## Main results

* `Ideal.isClosed_inertia_ringOfIntegers`, `Ideal.isClosed_stabilizer_ringOfIntegers`:
  inertia and decomposition subgroups are closed in the Krull topology.
* `Ideal.map_inertia_restrictNormalHom`, `Ideal.map_stabilizer_restrictNormalHom`:
  restriction maps inertia and decomposition onto the corresponding subgroups at the contraction.
* `Ideal.map_inertia_restrictScalarsHom`, `Ideal.map_stabilizer_restrictScalarsHom`:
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

private local instance (L : Type*) [Field L] : TopologicalSpace (𝓞 L) := ⊥
private local instance (L : Type*) [Field L] : DiscreteTopology (𝓞 L) := ⟨rfl⟩
private local instance (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ContinuousSMul (L ≃ₐ[K] L) (𝓞 L) :=
  TauCeti.NumberField.RingOfIntegers.continuousSMul K L

namespace Ideal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Inertia at an ideal of the ring of integers of a field extension is Krull closed. -/
theorem isClosed_inertia_ringOfIntegers (Q : Ideal (𝓞 L)) :
    IsClosed (Q.inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) := by
  exact Q.isClosed_inertia

/-- Decomposition at an ideal of the ring of integers of a field extension is Krull closed. -/
theorem isClosed_stabilizer_ringOfIntegers (Q : Ideal (𝓞 L)) :
    IsClosed (stabilizer (L ≃ₐ[K] L) Q : Set (L ≃ₐ[K] L)) := by
  exact Q.isClosed_stabilizer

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
  apply congrArg (Subgroup.map (AlgEquiv.restrictScalarsHom K))
  ext σ
  simp only [Subgroup.mem_comap, Ideal.mem_inertia, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_smul_ringOfIntegers]

/-- The upper decomposition group maps under scalar restriction onto the intersection of the
original decomposition group with the subgroup fixing the intermediate field. -/
theorem map_stabilizer_restrictScalarsHom (Q : Ideal (𝓞 L)) :
    (stabilizer (L ≃ₐ[M] L) Q).map (AlgEquiv.restrictScalarsHom K) =
      stabilizer (L ≃ₐ[K] L) Q ⊓ (AlgEquiv.restrictScalarsHom K :
        (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range := by
  rw [inf_comm, ← Subgroup.map_comap_eq]
  apply congrArg (Subgroup.map (AlgEquiv.restrictScalarsHom K))
  ext σ
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_smul_ideal]

variable [Normal K M] [IsGalois K L]

private theorem map_inertia_stabilizer_restrictNormalHom (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (Q.inertia (L ≃ₐ[K] L)).map (AlgEquiv.restrictNormalHom M) =
        (Q.under (𝓞 M)).inertia (M ≃ₐ[K] M) ∧
      (stabilizer (L ≃ₐ[K] L) Q).map (AlgEquiv.restrictNormalHom M) =
        stabilizer (M ≃ₐ[K] M) (Q.under (𝓞 M)) := by
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let H := (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (isCompact_range (AlgEquiv.continuous_restrictScalarsHom K M L))
  have : IsGaloisGroup H M L := IsGaloisGroup.range_restrictScalarsHom K M L
  -- The profinite restriction lemmas use the subgroup action induced from the action of
  -- `L ≃ₐ[K] L` on `𝓞 L`; the invariant-ring lemma lifts the subgroup action on `L` instead.
  have : Algebra.IsInvariant (𝓞 M) (𝓞 L) H :=
    ⟨fun x hx ↦ (TauCeti.NumberField.RingOfIntegers.isInvariant
      (M := M) (L := L) (G := H)).isInvariant x hx⟩
  exact ⟨Ideal.map_inertia_of_surjective_of_profinite _ H (Q.under (𝓞 M)) Q
    (AlgEquiv.restrictNormalHom_surjective L)
    (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K M L).le
    NumberField.algebraMap_restrictNormal_smul,
    Ideal.map_stabilizer_of_surjective_of_profinite _ H (Q.under (𝓞 M)) Q
      (AlgEquiv.restrictNormalHom_surjective L)
      (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K M L).le
      NumberField.algebraMap_restrictNormal_smul⟩

/-- In a Galois extension, restriction to a normal intermediate extension takes inertia onto
inertia, including when the upper field or the intermediate field has infinite degree. -/
@[simp]
theorem map_inertia_restrictNormalHom (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (Q.inertia (L ≃ₐ[K] L)).map (AlgEquiv.restrictNormalHom M) =
      (Q.under (𝓞 M)).inertia (M ≃ₐ[K] M) :=
  (map_inertia_stabilizer_restrictNormalHom Q).1

/-- In a Galois extension, restriction to a normal intermediate extension takes decomposition
onto decomposition, including when the upper field or the intermediate field has infinite
degree. -/
@[simp]
theorem map_stabilizer_restrictNormalHom (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    (stabilizer (L ≃ₐ[K] L) Q).map (AlgEquiv.restrictNormalHom M) =
      stabilizer (M ≃ₐ[K] M) (Q.under (𝓞 M)) :=
  (map_inertia_stabilizer_restrictNormalHom Q).2

end Tower

variable [IsGalois K L]

/-- Primes of the ring of integers of a possibly infinite Galois extension lying above the same
prime are conjugate. Thus inertia and decomposition at different choices of prime above a fixed
base prime are conjugate by `Ideal.inertia_smul` and
`MulAction.stabilizer_smul_eq_stabilizer_map_conj`. -/
theorem exists_smul_eq_of_under_eq_ringOfIntegers (P Q : Ideal (𝓞 L)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) : ∃ σ : L ≃ₐ[K] L, Q = σ • P := by
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) :=
    TauCeti.NumberField.RingOfIntegers.isInvariant
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

variable [NumberField K]

/-- For a chosen prime of a possibly infinite Galois extension of a number field, inertia is
trivial exactly when the contracted prime is unramified in every finite Galois subextension. -/
theorem inertia_eq_bot_iff_forall_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊥ ↔ ∀ E : FiniteGaloisIntermediateField K L,
      Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E)) := by
  constructor
  · intro h E
    have : NumberField E := NumberField.of_module_finite K E
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot,
      ← Ideal.map_inertia_restrictNormalHom Q, h, Subgroup.map_bot]
  · intro h
    apply eq_bot_iff.mpr
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    refine TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun E ↦ ?_
    have : NumberField E := NumberField.of_module_finite K E
    have hE := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K) (Q.under (𝓞 E))).mp (h E)
    rw [← Ideal.map_inertia_restrictNormalHom Q] at hE
    exact Subgroup.mem_bot.mp (hE ▸ Subgroup.mem_map_of_mem (AlgEquiv.restrictNormalHom E) hσ)

/-- A chosen prime of a possibly infinite Galois extension of a number field is totally ramified
at every finite Galois level exactly when its inertia is the full Galois group. -/
theorem inertia_eq_top_iff_forall_ramificationIdx_eq_finrank (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊤ ↔ ∀ E : FiniteGaloisIntermediateField K L,
      (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E := by
  constructor
  · intro h E
    have : NumberField E := NumberField.of_module_finite K E
    rw [← Ideal.inertia_eq_top_iff_ramificationIdx_eq_finrank,
      ← Ideal.map_inertia_restrictNormalHom Q, h,
      Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective L)]
  · intro h
    apply eq_top_iff.mpr
    intro σ _
    refine (Q.inertia (L ≃ₐ[K] L)).topologicalClosure_minimal le_rfl
      (Q.isClosed_inertia_ringOfIntegers (K := K)) ?_
    refine TauCeti.mem_topologicalClosure_iff_forall_restrictNormalHom.mpr fun E ↦ ?_
    have : NumberField E := NumberField.of_module_finite K E
    rw [Ideal.map_inertia_restrictNormalHom Q,
      (Ideal.inertia_eq_top_iff_ramificationIdx_eq_finrank _).mpr (h E)]
    exact Subgroup.mem_top _

/-- Full inertia implies total ramification at the contracted prime even in a finite intermediate
field which is not normal. -/
theorem ramificationIdx_under_eq_finrank_of_inertia_eq_top (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hQ : Q.inertia (L ≃ₐ[K] L) = ⊤) (E : IntermediateField K L) [FiniteDimensional K E] :
    (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E := by
  let F := FiniteGaloisIntermediateField.normalClosure K E
  let _ : Algebra E F := (IntermediateField.inclusion
    (FiniteGaloisIntermediateField.le_normalClosure K E)).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField F := NumberField.of_module_finite K F
  have hF := (Q.inertia_eq_top_iff_forall_ramificationIdx_eq_finrank.mp hQ) F
  have hE := ((Q.under (𝓞 F)).ramificationIdx_eq_finrank_iff_tower_of_numberField
    (K := K) (E := E)).mp hF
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
  have hF := Q.inertia_eq_bot_iff_forall_isUnramifiedAt.mp hQ F
  simpa only [Ideal.under_under] using
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) ((Q.under (𝓞 F)).under (𝓞 E)) (Q.under (𝓞 F))

end Ideal
