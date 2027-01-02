/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.Quaternion.Adelic.FinitePlace
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.GroupTheory.DoubleCoset.Mass
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology

/-!
# The arithmetic groups attached to a level of a quaternion algebra

Let `K` be the fraction field of a Dedekind domain `R`, for example a number field with its ring of
integers, let `𝔸ᶠ` be its ring of finite adeles, let `a, b ∈ K` and let `D = ℍ[K,a,b]`, with finite
adelic points `D(𝔸ᶠ) = ℍ[𝔸ᶠ,a,b]`. For a subgroup `U` of `D(𝔸ᶠ)ˣ`, a *level*, and a unit `x` of
`D(𝔸ᶠ)`, this file studies the group

`Γ_{x,U} = Dˣ ∩ x U x⁻¹ = TauCeti.QuaternionAlgebra.levelArithmetic x U`

of the rational units whose diagonal image
(`TauCeti.QuaternionAlgebra.finiteAdelicUnitEmbedding`) lies in `x U x⁻¹`. Up to conjugation in `Dˣ`
it depends only on the class of `x` in `Dˣ \ D(𝔸ᶠ)ˣ / U`. Since scalars commute with `x`, the group
of scalars `Kˣ ∩ Γ_{x,U}` is `Kˣ ∩ U`, whatever `x` is.

If `D` is totally definite and `U` is compact then `Γ_{x,U}` is finite modulo its scalars, but it
can be infinite. So the class of `x` is given the weight `1 / [Γ_{x,U} : Kˣ ∩ U]`. We prove the
comparison of the total weights of two levels `U' ≤ U`: with `x` running over representatives of the
classes,

`[Kˣ ∩ U : Kˣ ∩ U'] · ∑_{Dˣ \ D(𝔸ᶠ)ˣ / U'} 1 / [Γ_{x,U'} : Kˣ ∩ U'] =
  [U : U'] · ∑_{Dˣ \ D(𝔸ᶠ)ˣ / U} 1 / [Γ_{x,U} : Kˣ ∩ U]`.

## Main definitions

* `TauCeti.QuaternionAlgebra.levelArithmetic`: the group `Γ_{x,U} = Dˣ ∩ x U x⁻¹`.
* `TauCeti.QuaternionAlgebra.ClassSet`: the class set `Dˣ \ D(𝔸ᶠ)ˣ / U`.
* `TauCeti.QuaternionAlgebra.levelScalars`: the group of finite ideles that are, as scalar
  quaternions, in `U`.

## Main results

* `TauCeti.QuaternionAlgebra.levelArithmetic_mul_of_mem`,
  `TauCeti.QuaternionAlgebra.levelArithmetic_finiteAdelicUnitEmbedding_mul`: dependence on the
  double coset.
* `TauCeti.QuaternionAlgebra.levelArithmetic_conj_smul`: conjugating the level.
* `TauCeti.QuaternionAlgebra.comap_unitsMap_algebraMap_levelArithmetic`:
  `Kˣ ∩ Γ_{x,U} = Kˣ ∩ U`.
* `TauCeti.QuaternionAlgebra.relIndex_mul_natCard_levelUnits_levelScalars`: the order of `Γ_{x,U}`
  in terms of its index modulo scalars and the units of `R` in `U`.
* `TauCeti.QuaternionAlgebra.relIndex_mul_finsum_inv_relIndex_levelArithmetic`: the comparison of
  the total weights of two levels.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), Chapters 25
  and 27.
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–8.
-/

public section

noncomputable section

open IsDedekindDomain
open scoped Pointwise Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {a b : K}

/-! ### The arithmetic group of a level -/

/-- The group `Γ_{x,U} = Dˣ ∩ x U x⁻¹` attached to a level `U` and a unit `x` over the finite
adeles: the units of `D = ℍ[K,a,b]` whose diagonal image lies in `x U x⁻¹`. -/
def levelArithmetic (x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)
    (U : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    Subgroup ℍ[K,a,b]ˣ :=
  (MulAut.conj x • U).comap (finiteAdelicUnitEmbedding R a b)

/-- The **class set** `Dˣ \ ℍ[𝔸ᶠ,a,b]ˣ / U` of the level `U`, for `D = ℍ[K,a,b]`. It is an
abbreviation, so that the lemmas about `DoubleCoset.Quotient` apply to it. -/
abbrev ClassSet (U : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) : Type _ :=
  DoubleCoset.Quotient ((finiteAdelicUnitEmbedding R a b).range :
    Set ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) U

/-- The finite ideles that lie in the level `U` when viewed as scalar quaternions. -/
def levelScalars (U : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    Subgroup (FiniteAdeleRing R K)ˣ :=
  U.comap (Units.map (algebraMap (FiniteAdeleRing R K)
    ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] : FiniteAdeleRing R K →* _))

/-- `Γ_{x,U}` is the preimage of `x U x⁻¹` under the diagonal. -/
theorem levelArithmetic_def (x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)
    (U : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    levelArithmetic x U = (MulAut.conj x • U).comap (finiteAdelicUnitEmbedding R a b) :=
  (rfl)

/-- `levelScalars U` is the preimage of `U` under the inclusion of the scalars. -/
theorem levelScalars_def
    (U : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    levelScalars U = U.comap (Units.map (algebraMap (FiniteAdeleRing R K)
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] : FiniteAdeleRing R K →* _)) :=
  (rfl)

variable {x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ}
  {U U' : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ}

/-- A rational unit `γ` lies in `Γ_{x,U}` exactly when `x⁻¹ γ x ∈ U`. -/
@[simp]
theorem mem_levelArithmetic_iff {γ : ℍ[K,a,b]ˣ} :
    γ ∈ levelArithmetic x U ↔ x⁻¹ * finiteAdelicUnitEmbedding R a b γ * x ∈ U := by
  simp [levelArithmetic, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]

/-- A finite idele lies in `levelScalars U` exactly when the scalar quaternion lies in `U`. -/
@[simp]
theorem mem_levelScalars_iff {z : (FiniteAdeleRing R K)ˣ} :
    z ∈ levelScalars U ↔ Units.map (algebraMap (FiniteAdeleRing R K)
      ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] : FiniteAdeleRing R K →* _) z ∈ U :=
  Iff.rfl

variable (U) in
/-- At `x = 1` the group `Γ_{1,U}` is the preimage of `U` under the diagonal. -/
theorem levelArithmetic_one :
    levelArithmetic 1 U = U.comap (finiteAdelicUnitEmbedding R a b) := by
  ext; simp

variable (x) in
/-- The whole group as level gives all rational units. -/
@[simp]
theorem levelArithmetic_top : levelArithmetic x ⊤ = ⊤ := by
  ext; simp

variable (x) in
/-- When `R` is not a field, the trivial level gives only the identity. -/
theorem levelArithmetic_bot (hR : ¬IsField R) : levelArithmetic x ⊥ = ⊥ := by
  ext γ
  simp [mul_assoc, inv_mul_eq_one,
    map_eq_one_iff _ (finiteAdelicUnitEmbedding_injective R a b hR)]

/-- Every finite idele is a scalar of the whole group. -/
@[simp]
theorem levelScalars_top : levelScalars (⊤ : Subgroup
    ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) = ⊤ :=
  Subgroup.comap_top _

/-- The trivial level has only the trivial scalar. -/
@[simp]
theorem levelScalars_bot : levelScalars (⊥ : Subgroup
    ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) = ⊥ := by
  rw [levelScalars_def, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]
  exact Units.map_injective algebraMap_injective

variable (x) in
/-- `Γ_{x,U}` is monotone in the level. -/
@[gcongr]
theorem levelArithmetic_mono (h : U' ≤ U) : levelArithmetic x U' ≤ levelArithmetic x U :=
  Subgroup.comap_mono (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h)

/-- The group of scalars of a level is monotone in the level. -/
@[gcongr]
theorem levelScalars_mono (h : U' ≤ U) : levelScalars U' ≤ levelScalars U :=
  Subgroup.comap_mono h

/-- **Right translation by the level.** `Γ_{xu,U} = Γ_{x,U}` for `u ∈ U`. -/
theorem levelArithmetic_mul_of_mem
    {u : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ} (hu : u ∈ U) :
    levelArithmetic (x * u) U = levelArithmetic x U := by
  rw [levelArithmetic, levelArithmetic, conj_mul_smul, Subgroup.conj_smul_eq_self_of_mem hu]

variable (x U) in
/-- **Left translation by a rational unit.** `Γ_{γx,U} = γ Γ_{x,U} γ⁻¹` for `γ ∈ Dˣ`. -/
theorem levelArithmetic_finiteAdelicUnitEmbedding_mul (γ : ℍ[K,a,b]ˣ) :
    levelArithmetic (finiteAdelicUnitEmbedding R a b γ * x) U =
      (levelArithmetic x U).map (MulAut.conj γ).toMonoidHom := by
  ext δ
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

variable (x U) in
/-- **Conjugating the level.** `Γ_{x, yUy⁻¹} = Γ_{xy,U}`. -/
@[simp]
theorem levelArithmetic_conj_smul
    (y : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    levelArithmetic x (MulAut.conj y • U) = levelArithmetic (x * y) U := by
  rw [levelArithmetic, levelArithmetic, conj_mul_smul]

variable (U) in
/-- Conjugate levels have the same scalars. -/
@[simp]
theorem levelScalars_conj_smul
    (y : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    levelScalars (MulAut.conj y • U) = levelScalars U := by
  ext z
  rw [mem_levelScalars_iff, mem_levelScalars_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv, mul_assoc,
    (Algebra.commute_unitsMap_algebraMap_left z y).eq, inv_mul_cancel_left]

variable (x U) in
/-- The diagonal image of `Γ_{x,U}` is the intersection of the diagonal image of `Dˣ` with
`x U x⁻¹`. -/
theorem map_levelArithmetic :
    (levelArithmetic x U).map (finiteAdelicUnitEmbedding R a b) =
      mackeySubgroup x U (finiteAdelicUnitEmbedding R a b).range := by
  rw [levelArithmetic, Subgroup.map_comap_eq, mackeySubgroup_def]

variable (x U) in
/-- **The scalars of `Γ_{x,U}` do not depend on `x`**: `Kˣ ∩ Γ_{x,U} = Kˣ ∩ U`. -/
theorem comap_unitsMap_algebraMap_levelArithmetic :
    (levelArithmetic x U).comap (Units.map (algebraMap K ℍ[K,a,b] : K →* _)) =
      (levelScalars U).comap (FiniteAdeleRing.unitEmbedding R K) := by
  ext c
  rw [Subgroup.mem_comap, Subgroup.mem_comap, mem_levelArithmetic_iff, mem_levelScalars_iff,
    finiteAdelicUnitEmbedding_unitsMap_algebraMap, mul_assoc,
    (Algebra.commute_unitsMap_algebraMap_left _ x).eq, inv_mul_cancel_left]

/-- If the scalars of `U` are integral units, for instance if `U` is compact, then
`Kˣ ∩ Γ_{x,U}` consists of units of `R`, and the order of `Γ_{x,U}` is the product of
`[Γ_{x,U} : Kˣ ∩ Γ_{x,U}]` and the order of the group of these units of `R`. Here an infinite index
or order counts as `0`. -/
theorem relIndex_mul_natCard_levelUnits_levelScalars
    (hU : levelScalars U ≤ FiniteAdeleRing.integralUnits R K)
    (x : ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
    (Units.map (algebraMap K ℍ[K,a,b] : K →* _)).range.relIndex (levelArithmetic x U) *
      Nat.card (levelScalars U).levelUnits = Nat.card (levelArithmetic x U) := by
  have hK : Function.Injective (Units.map (algebraMap K ℍ[K,a,b] : K →* ℍ[K,a,b])) :=
    Units.map_injective (algebraMap K ℍ[K,a,b]).injective
  have hR : Function.Injective (Units.map (algebraMap R K : R →* K)) :=
    Units.map_injective (IsFractionRing.injective R K)
  have h : Nat.card (levelScalars U).levelUnits = Nat.card
      ((Units.map (algebraMap K ℍ[K,a,b] : K →* _)).range ⊓ levelArithmetic x U : Subgroup _) := by
    rw [← Subgroup.map_comap_eq, comap_unitsMap_algebraMap_levelArithmetic,
      ← Subgroup.map_levelUnits_eq_comap_unitEmbedding _ hU,
      Subgroup.card_map_of_injective hK, Subgroup.card_map_of_injective hR]
  rw [h, Subgroup.relIndex_mul_card]

section Topology

variable [TopologicalSpace ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]]
  [IsModuleTopology (FiniteAdeleRing R K)
    ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]]

/-- The scalars of a compact level form a compact group of finite ideles. -/
theorem isCompact_levelScalars
    (hU : IsCompact (U : Set ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)) :
    IsCompact (levelScalars U : Set (FiniteAdeleRing R K)ˣ) := by
  rw [levelScalars_def]
  exact (Topology.IsClosedEmbedding.units_map
    (isClosedEmbedding_algebraMap ..)).isCompact_preimage hU

/-- The scalars of an open level form an open group of finite ideles. -/
theorem isOpen_levelScalars
    (hU : IsOpen (U : Set ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)) :
    IsOpen (levelScalars U : Set (FiniteAdeleRing R K)ˣ) := by
  rw [levelScalars_def]
  exact hU.preimage (Continuous.units_map _ (isEmbedding_algebraMap ..).continuous)

end Topology

/-! ### Comparing the weights of two levels -/

/-- **The weighted class numbers of two levels.** Let `U' ≤ U` be levels of finite index, and let
`c'` and `c` choose representatives of the classes `Dˣ \ D(𝔸ᶠ)ˣ / U'` and `Dˣ \ D(𝔸ᶠ)ˣ / U`. Weight
the class of `x` at level `U` by `1 / [Γ_{x,U} : Kˣ ∩ U]`. Then `[Kˣ ∩ U : Kˣ ∩ U']` times the
total weight at level `U'` is `[U : U']` times the total weight at level `U`. An infinite index has
weight `0`, and a sum with infinite support is `0`. -/
theorem relIndex_mul_finsum_inv_relIndex_levelArithmetic (hle : U' ≤ U) [U'.IsFiniteRelIndex U]
    (c : ClassSet U → ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)
    (hc : ∀ q, DoubleCoset.mk (finiteAdelicUnitEmbedding R a b).range U (c q) = q)
    (c' : ClassSet U' → ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ)
    (hc' : ∀ q, DoubleCoset.mk (finiteAdelicUnitEmbedding R a b).range U' (c' q) = q) :
    (((levelScalars U').comap (FiniteAdeleRing.unitEmbedding R K)).relIndex
        ((levelScalars U).comap (FiniteAdeleRing.unitEmbedding R K)) : ℚ) *
      ∑ᶠ q : ClassSet U',
        ((Units.map (algebraMap K ℍ[K,a,b] : K →* _)).range.relIndex
          (levelArithmetic (c' q) U') : ℚ)⁻¹ =
      U'.relIndex U * ∑ᶠ q : ClassSet U,
        ((Units.map (algebraMap K ℍ[K,a,b] : K →* _)).range.relIndex
          (levelArithmetic (c q) U) : ℚ)⁻¹ := by
  by_cases hR : IsField R
  · -- There are no finite places, so the ring of finite adeles is trivial.
    have : Subsingleton (FiniteAdeleRing R K) := ⟨fun _ _ ↦ FiniteAdeleRing.ext K fun v ↦
      (Ring.not_isField_iff_exists_prime.2 ⟨_, v.ne_bot, v.isPrime⟩ hR).elim⟩
    have : Subsingleton ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b] :=
      (equivTuple _ _ _).subsingleton
    obtain rfl : U' = U := Subgroup.ext fun u ↦ by simp [Subsingleton.elim u 1]
    obtain rfl : c' = c := Subsingleton.elim _ _
    simp
  -- Apply the formula for groups to the diagonal image of the scalars `Kˣ`, a central subgroup.
  let s : Kˣ →* ℍ[K,a,b]ˣ := Units.map (algebraMap K ℍ[K,a,b] : K →* _)
  let ι := finiteAdelicUnitEmbedding R a b
  have hι : Function.Injective ι := finiteAdelicUnitEmbedding_injective R a b hR
  have hN : (s.range.map ι).Normal := Subgroup.normal_of_le_center <| by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [finiteAdelicUnitEmbedding_unitsMap_algebraMap]
    exact Subgroup.range_unitsMap_algebraMap_le_center _ _ ⟨_, rfl⟩
  have key := relIndex_mul_finsum_doubleCoset_inv_relIndex (Subgroup.map_le_range ι s.range) hle
    c hc c' hc'
  have hidx (V : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) (x) :
      (s.range.map ι).relIndex (mackeySubgroup x V ι.range) =
        s.range.relIndex (levelArithmetic x V) := by
    rw [← map_levelArithmetic, Subgroup.relIndex_map_map_of_injective _ _ hι]
  have hscal : U'.relIndex (s.range.map ι ⊓ U) =
      ((levelScalars U').comap (FiniteAdeleRing.unitEmbedding R K)).relIndex
        ((levelScalars U).comap (FiniteAdeleRing.unitEmbedding R K)) := by
    have h (V : Subgroup ℍ[FiniteAdeleRing R K,algebraMap K _ a,algebraMap K _ b]ˣ) :
        (levelScalars V).comap (FiniteAdeleRing.unitEmbedding R K) = V.comap (ι.comp s) := by
      rw [← comap_unitsMap_algebraMap_levelArithmetic 1, levelArithmetic_one,
        Subgroup.comap_comap]
    rw [h, h, Subgroup.relIndex_comap, Subgroup.map_comap_eq, MonoidHom.range_comp]
  simpa only [hidx, hscal] using key

end TauCeti.QuaternionAlgebra
