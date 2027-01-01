/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Galois
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Invariant.Profinite.Basic
import TauCeti.RingTheory.Invariant.Profinite.Inertia
import TauCeti.RingTheory.RamificationInertia.Bijective
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Inertia and decomposition in possibly infinite Galois extensions

For a field extension, the ring of integers is the integral closure of `ℤ`, even when the
top field has infinite degree. A prime of that ring defines decomposition and inertia subgroups
of the Galois group by the usual ideal stabilizer and residue action. These subgroups are closed
in the Krull topology. For a Galois extension, restriction to any normal intermediate extension
maps both subgroups onto the corresponding subgroups of the contracted prime.

If a subgroup `H` contains the decomposition group at `Q`, the residue degree below `Q` in `L ^ H`
is one. This holds over any base field and for every such subgroup, open or not, and in particular
for the decomposition field: an integer of `L ^ H` is fixed by the decomposition group, which maps
onto the Galois group of the residue extension, so its residue class comes from the base integers.

Primes lying over the same base prime are conjugate under the Galois group. Over a number field,
triviality and totality of inertia can be checked in all finite Galois subextensions. In the
latter case the ramification index equals the field degree. Total ramification descends to
arbitrary finite intermediate fields by multiplicativity of ramification indices, and
unramifiedness descends along `Ideal.LiesOver`.

## Main results

* `Ideal.isClosed_inertia_ringOfIntegers`, `Ideal.isClosed_stabilizer_ringOfIntegers`:
  inertia and decomposition subgroups are closed in the Krull topology.
* `Ideal.map_inertia_restrictNormalHom`, `Ideal.map_stabilizer_restrictNormalHom`:
  restriction maps inertia and decomposition onto the corresponding subgroups at the contraction.
* `Ideal.restrictNormalHom_mem_stabilizer_under_iff`: when the restriction of an automorphism lies
  in the decomposition group of the contraction.
* `Ideal.exists_algebraMap_sub_mem_of_stabilizer_smul_sub_mem`: in a Galois extension, each class
  fixed by the decomposition group at a prime has a representative in the base integers.
* `Ideal.inertiaDeg_under_fixedField_eq_one_of_stabilizer_le`: the residue degree is one below the
  fixed field of any subgroup containing the decomposition group.
* `Ideal.exists_smul_eq_of_under_eq_ringOfIntegers`: primes over the same base prime are conjugate.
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
  refine ⟨Ideal.map_inertia_of_surjective_of_profinite _ H _ Q ?a ?b ?c,
    Ideal.map_stabilizer_of_surjective_of_profinite _ H _ Q ?a ?b ?c⟩
  · exact AlgEquiv.restrictNormalHom_surjective L
  · exact (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K M L).le
  · simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
    exact NumberField.algebraMap_restrictNormal_smul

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

omit [IsGalois K L] in
/-- The restriction of `σ` to a normal intermediate extension `M` lies in the decomposition group of
the contraction of an ideal `Q` exactly when `σ` preserves membership in `Q` for the integers of
`M`. The extension `L/K` need not be Galois, and `σ` need not stabilize `Q`. -/
theorem restrictNormalHom_mem_stabilizer_under_iff {σ : L ≃ₐ[K] L} {Q : Ideal (𝓞 L)} :
    AlgEquiv.restrictNormalHom M σ ∈ stabilizer (M ≃ₐ[K] M) (Q.under (𝓞 M)) ↔
      ∀ x : 𝓞 M, σ • algebraMap (𝓞 M) (𝓞 L) x ∈ Q ↔ algebraMap (𝓞 M) (𝓞 L) x ∈ Q := by
  have h (x : 𝓞 M) : σ • algebraMap (𝓞 M) (𝓞 L) x ∈ Q ↔
      AlgEquiv.restrictNormalHom M σ • x ∈ Q.under (𝓞 M) := by
    rw [under_def, mem_comap, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
      NumberField.algebraMap_restrictNormal_smul]
  simp_rw [h, mem_stabilizer_iff]
  refine ⟨fun hσ x ↦ ?_, fun hσ ↦ ?_⟩
  · nth_rw 1 [← hσ]
    exact smul_mem_pointwise_smul_iff
  · ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem]
    have := hσ ((AlgEquiv.restrictNormalHom M σ)⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm

end Tower

variable [IsGalois K L]

/-- In a Galois extension `L/K`, if the class of an integer `y` modulo a prime `Q` is fixed by the
decomposition group at `Q`, then `y` is congruent modulo `Q` to an integer of `K`. -/
theorem exists_algebraMap_sub_mem_of_stabilizer_smul_sub_mem (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {y : 𝓞 L} (hy : ∀ σ ∈ stabilizer (L ≃ₐ[K] L) Q, σ • y - y ∈ Q) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) a - y ∈ Q := by
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) :=
    TauCeti.NumberField.RingOfIntegers.isInvariant
  rcases eq_or_ne Q ⊥ with rfl | hQ
  · -- Every automorphism fixes the zero ideal, so `y` comes from `𝓞 K`.
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 K) (G := L ≃ₐ[K] L) y
      fun σ ↦ sub_eq_zero.mp (mem_bot.mp (hy σ (mem_stabilizer_iff.2 (smul_bot σ))))
    exact ⟨a, by rw [ha, sub_self]; exact zero_mem _⟩
  -- The residue field of `𝓞 K` is algebraic over a finite field, hence perfect, so the residue
  -- extension is Galois, and the decomposition group acts through its full Galois group.
  let P := Q.under (𝓞 K)
  let p := Q.under ℤ
  have hp : p ≠ ⊥ := under_ne_bot _ hQ
  have hpm : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp inferInstance
  have hPp : P.under ℤ = p := under_under Q
  have : P.LiesOver p := ⟨hPp.symm⟩
  have : Q.IsMaximal := isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) Q hpm
  have : P.IsMaximal := isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) P (hPp ▸ hpm)
  let _ : Field (ℤ ⧸ p) := Quotient.field p
  let _ : Field (𝓞 K ⧸ P) := Quotient.field P
  let _ : Field (𝓞 L ⧸ Q) := Quotient.field Q
  have : Finite (ℤ ⧸ p) := finiteQuotientOfFreeOfNeBot p hp
  have : Algebra.IsAlgebraic (ℤ ⧸ p) (𝓞 K ⧸ P) := Algebra.IsIntegral.isAlgebraic
  have : PerfectField (𝓞 K ⧸ P) := Algebra.IsAlgebraic.perfectField (ℤ ⧸ p)
  obtain ⟨a, ha⟩ :=
    (Quotient.mem_range_algebraMap_iff_stabilizerHom_fixed_of_profinite (L ≃ₐ[K] L) P Q
      (Quotient.mk Q y)).2 fun σ ↦ by
        rw [Quotient.stabilizerHom_apply, Subgroup.smul_def]
        exact Quotient.eq.2 (hy σ σ.property)
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
  exact ⟨a, by rwa [Quotient.algebraMap_mk_of_liesOver, Quotient.eq] at ha⟩

/-- **Above the decomposition group the residue degree is one.** If a subgroup `H` contains the
decomposition group at `Q`, then the prime below `Q` in `L ^ H` has residue degree one over `𝓞 K`.
Here `K` is any field, the Galois extension `L/K` may be infinite and `H` need not be open, so `H`
may be the decomposition group itself. -/
theorem inertiaDeg_under_fixedField_eq_one_of_stabilizer_le (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {H : Subgroup (L ≃ₐ[K] L)} (hD : stabilizer (L ≃ₐ[K] L) Q ≤ H) :
    (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 K) = 1 := by
  -- Every residue class below `Q` in `L ^ H` is represented in `𝓞 K`, because the decomposition
  -- group fixes the integers of `L ^ H`.
  let E := IntermediateField.fixedField H
  have hsurj : Function.Surjective
      ((Quotient.mk (Q.under (𝓞 E))).comp (algebraMap (𝓞 K) (𝓞 E))) := by
    refine Quotient.mk_surjective.forall.2 fun x ↦ ?_
    have hfix : ∀ σ ∈ stabilizer (L ≃ₐ[K] L) Q,
        σ • algebraMap (𝓞 E) (𝓞 L) x = algebraMap (𝓞 E) (𝓞 L) x := fun σ hσ ↦
      NumberField.RingOfIntegers.ext <| (NumberField.RingOfIntegers.coe_smul' _ _).trans <|
        (IntermediateField.mem_fixedField_iff H _).1 (x : E).property σ (hD hσ)
    obtain ⟨a, ha⟩ := Q.exists_algebraMap_sub_mem_of_stabilizer_smul_sub_mem
      (fun σ hσ ↦ by
        rw [hfix σ hσ, sub_self]
        exact Q.zero_mem)
    refine ⟨a, ?_⟩
    rwa [RingHom.comp_apply, Quotient.eq, mem_under, map_sub,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) (𝓞 L)]
  simpa only [mk_ker] using inertiaDeg_ker_eq_one_of_surjective_comp hsurj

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
    (hQ : Q.inertia (L ≃ₐ[K] L) = ⊤) (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [FiniteDimensional K E] :
    (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E := by
  let F := IntermediateField.normalClosure K E L
  have : NumberField F := NumberField.of_module_finite K F
  have hF := Q.inertia_eq_top_iff_forall_ramificationIdx_eq_finrank.mp hQ ⟨F⟩
  have hE := ((Q.under (𝓞 F)).ramificationIdx_eq_finrank_iff_tower_of_numberField
    (K := K) (E := E)).mp hF
  simpa only [Ideal.under_under] using hE.1

/-- Trivial inertia implies unramifiedness at the contracted prime even in a finite intermediate
field which is not normal. -/
theorem isUnramifiedAt_under_of_inertia_eq_bot (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hQ : Q.inertia (L ≃ₐ[K] L) = ⊥) (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [FiniteDimensional K E] :
    Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E)) := by
  let F := IntermediateField.normalClosure K E L
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField F := NumberField.of_module_finite K F
  have hF := Q.inertia_eq_bot_iff_forall_isUnramifiedAt.mp hQ ⟨F⟩
  simpa only [Ideal.under_under] using
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) ((Q.under (𝓞 F)).under (𝓞 E)) (Q.under (𝓞 F))

end Ideal
