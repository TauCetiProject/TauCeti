/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.Basic
import TauCeti.Analysis.AbsoluteValue.Discrete
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Extension.Tower
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.WithAbs
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# Finite extensions of generalized global fields

Let `K` be a generalized global field and `L / K` a finite extension. This file shows that the
admissible family `Height.GeneralizedGlobalField.extendAbsValues K L` of absolute values of `L`
extending the one of `K` makes `L` a generalized global field,
`Height.GeneralizedGlobalField.extend K L` (Conrad, §8). It is a definition and not an instance,
because `L` can be a finite extension of several generalized global fields, and can have a family
of its own.

The conditions on the archimedean absolute values are read off from the infinite places of `L`:
above an infinite place of `K` of multiplicity `m`, an infinite place `w` of `L` is counted
`m_w / m` times for each of its `m` occurrences, so `m_w` times in all. A nonarchimedean absolute
value `w` of `L` above `v` is discrete because its values are values of `v`
(`AbsoluteValue.exists_apply_eq_normalizedExtension`), and its completion is geometrically reduced
over `L` because it is a quotient of the base change to `L` of the completion of `K` at `v`
(`AbsoluteValue.isGeometricallyReduced_completion_of_liesOver`).

The extended family of `K` over itself is the given one
(`Height.GeneralizedGlobalField.extend_self`), and extending in two steps `L' / L / K` gives the
same family as extending at once (`Height.GeneralizedGlobalField.extend_trans`).

## Main definitions

* `Height.GeneralizedGlobalField.extend K L`: the finite extension `L` of `K` as a generalized
  global field.

## Main results

* `Height.GeneralizedGlobalField.mem_archAbsVal_extend`,
  `Height.GeneralizedGlobalField.mem_nonarchAbsVal_extend`: the members of the family of `L`.
* `Height.GeneralizedGlobalField.extend_restrict_of_mem_archAbsVal`,
  `Height.GeneralizedGlobalField.extend_restrict_of_mem_nonarchAbsVal`: the restrictions to `K` of
  the members of the family of `L`.
* `Height.GeneralizedGlobalField.extend_self`, `Height.GeneralizedGlobalField.extend_trans`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8, pp. 27–29.
-/

public section

noncomputable section

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues AbsoluteValue NumberField Module Function

open scoped TensorProduct

variable {K : Type*} [Field K]

variable [GeneralizedGlobalField K]

variable (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

variable {L} in
/-- An archimedean member of the family of `L` extending the one of `K` is archimedean. -/
private theorem not_isNonarchimedean_of_mem_extendAbsValues {u : AbsoluteValue L ℝ}
    (hu : u ∈ (extendAbsValues K L).archAbsVal) : ¬ IsNonarchimedean u :=
  (isNonarchimedean_iff_of_liesOver u (u.under K)).not.mpr
    (not_isNonarchimedean_of_mem_archAbsVal ((mem_archAbsVal_extendAbsValues L).mp hu))

variable {L} in
/-- An archimedean member of the family of `L` extending the one of `K` is counted with the
multiplicity of its infinite place: with `v` its restriction to `K`, it has multiplicity `m_u / m_v`
above each of the `m_v` occurrences of `v`. -/
private theorem count_archAbsVal_extendAbsValues [DecidableEq (AbsoluteValue L ℝ)]
    {u : AbsoluteValue L ℝ} (hu : u ∈ (extendAbsValues K L).archAbsVal) :
    (extendAbsValues K L).archAbsVal.count u =
      (u.infinitePlace (not_isNonarchimedean_of_mem_extendAbsValues hu)).mult := by
  classical
  have hu' := not_isNonarchimedean_of_mem_extendAbsValues hu
  have hv := (mem_archAbsVal_extendAbsValues L).mp hu
  have hv' := not_isNonarchimedean_of_mem_archAbsVal hv
  have hcount (v : AbsoluteValue K ℝ) (h : v ≠ u.under K) : (extendArch L v).count u = 0 := by
    refine Multiset.count_eq_zero_of_notMem fun hmem ↦ h ?_
    have := liesOver_of_mem_extendArch L hmem
    exact (LiesOver.under_eq u v).symm
  have : (u.infinitePlace hu').LiesOver ((u.under K).infinitePlace hv') := by
    -- Over a `v` that does not depend on `u`, `u` can be substituted by an `archExtension`.
    suffices ∀ (v : AbsoluteValue K ℝ) (hv : ¬ IsNonarchimedean v) [u.LiesOver v],
        (u.infinitePlace hu').LiesOver (v.infinitePlace hv) from this _ hv'
    intro v hv _
    obtain ⟨w, _, rfl⟩ := exists_archExtension_eq hv u
    rwa [infinitePlace_archExtension]
  rw [archAbsVal_extendAbsValues, Multiset.count_bind, Finset.sum_multiset_map_count,
    Finset.sum_eq_single (u.under K) (fun v _ h ↦ by rw [hcount v h, smul_zero])
      fun h ↦ (h (Multiset.mem_toFinset.mpr hv)).elim,
    count_archAbsVal_eq_mult hv, count_extendArch_of_liesOver hv' hu', smul_eq_mul,
    InfinitePlace.mult_mul_div_mult_of_liesOver]

variable {L} in
/-- Equivalent nonarchimedean members of the family of `L` extending the one of `K` are equal. -/
private theorem eq_of_mem_nonarchAbsVal_extendAbsValues_of_isEquiv {u w : AbsoluteValue L ℝ}
    (hu : u ∈ (extendAbsValues K L).nonarchAbsVal) (hw : w ∈ (extendAbsValues K L).nonarchAbsVal)
    (h : u.IsEquiv w) : u = w := by
  rw [nonarchAbsVal_extendAbsValues] at hu hw
  obtain ⟨⟨v, P⟩, rfl⟩ := hu
  obtain ⟨⟨v', P'⟩, rfl⟩ := hw
  rw [extendNonarch_mk, extendNonarch_mk] at h
  -- The underlying extensions of `v` and `v'` are equivalent, so `v` and `v'` are.
  have hv := isNonarchimedean _ v.property
  have hE : (extension hv P).IsEquiv (extension (isNonarchimedean _ v'.property) P') :=
    (isEquiv_normalizedExtension _ P).trans (h.trans (isEquiv_normalizedExtension _ P').symm)
  obtain rfl : v = v' := Subtype.ext <|
    eq_of_mem_nonarchAbsVal_of_isEquiv v.property v'.property fun a b ↦ by
      simpa only [extension_algebraMap] using hE (algebraMap K L a) (algebraMap K L b)
  rw [extension_injective hv (hE.eq_of_liesOver (isNontrivial_of_mem_nonarchAbsVal v.property))]

variable {L} in
/-- The nonarchimedean members of the family of `L` extending the one of `K` are discrete: their
values are values of the discrete members of the family of `K` below them. -/
private theorem exists_uniformizer_of_mem_extendAbsValues {u : AbsoluteValue L ℝ}
    (hu : u ∈ (extendAbsValues K L).nonarchAbsVal) :
    ∃ π : L, 0 < u π ∧ u π < 1 ∧ ∀ y : L, y ≠ 0 → ∃ n : ℤ, u y = u π ^ n := by
  rw [nonarchAbsVal_extendAbsValues] at hu
  obtain ⟨⟨v, P⟩, rfl⟩ := hu
  rw [extendNonarch_mk]
  have hv := isNonarchimedean _ v.property
  obtain ⟨π, h0, -, hπ⟩ := exists_uniformizer v.property
  refine exists_uniformizer_of_forall_eq_zpow ?_ h0.ne' fun y hy ↦ ?_
  · exact (isEquiv_normalizedExtension hv P).isNontrivial_congr.mp
      ((isNontrivial_iff_of_liesOver _ v.val).mpr (isNontrivial_of_mem_nonarchAbsVal v.property))
  · obtain ⟨a, ha⟩ := exists_apply_eq_normalizedExtension hv P y
    have ha0 : a ≠ 0 := v.val.ne_zero_iff.mp (ha ▸ (normalizedExtension hv P).ne_zero hy)
    rw [← ha]
    exact hπ a ha0

/-! ### The extended generalized global field -/

variable (K) in
/-- **A finite extension of a generalized global field is a generalized global field**, with the
family of absolute values `Height.GeneralizedGlobalField.extendAbsValues K L`: the archimedean
members are those above the archimedean members of `K`, each counted with the multiplicity of its
infinite place (that is, `m_u / m_v` times for each of the `m_v` occurrences of the member `v` of
`K` below it), and the nonarchimedean members are the normalized absolute values above the
nonarchimedean members of `K`. -/
@[instance_reducible]
def extend : GeneralizedGlobalField L where
  toAdmissibleAbsValues := extendAbsValues K L
  not_isNonarchimedean_of_mem_archAbsVal := not_isNonarchimedean_of_mem_extendAbsValues
  eq_of_mem_archAbsVal_of_isEquiv {u w} hu hw h := by
    have hu' := (mem_archAbsVal_extendAbsValues L).mp hu
    have huw : u.under K = w.under K :=
      eq_of_mem_archAbsVal_of_isEquiv hu' ((mem_archAbsVal_extendAbsValues L).mp hw) fun a b ↦ by
        simpa only [under_apply] using h _ _
    have : w.LiesOver (u.under K) := ⟨huw.symm⟩
    exact h.eq_of_liesOver (isNontrivial_of_mem_archAbsVal hu')
  count_archAbsVal {u} hu := by
    classical
    rw [← mult_infinitePlace_eq_ite (not_isNonarchimedean_of_mem_extendAbsValues hu)]
    convert count_archAbsVal_extendAbsValues hu
  eq_of_mem_nonarchAbsVal_of_isEquiv := eq_of_mem_nonarchAbsVal_extendAbsValues_of_isEquiv
  infinite_nonarchAbsVal := by
    have : Infinite (nonarchAbsVal : Set (AbsoluteValue K ℝ)) := infinite_nonarchAbsVal.to_subtype
    have := Infinite.of_surjective
      (Sigma.fst : (Σ v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        MaximalSpectrum (v.val.Completion ⊗[K] L)) → _) fun v ↦ ⟨⟨v, Classical.arbitrary _⟩, rfl⟩
    rw [nonarchAbsVal_extendAbsValues]
    exact Set.infinite_range_of_injective (extendNonarch_injective (K := K) L)
  exists_uniformizer := exists_uniformizer_of_mem_extendAbsValues
  isGeometricallyReduced_completion := by
    simp only [nonarchAbsVal_extendAbsValues]
    rintro _ ⟨⟨v, P⟩, rfl⟩
    have := isGeometricallyReduced_completion v.property
    rw [extendNonarch_mk]
    exact isGeometricallyReduced_completion_normalizedExtension _
      (isNontrivial_of_mem_nonarchAbsVal v.property) P

@[simp]
theorem toAdmissibleAbsValues_extend :
    (extend K L).toAdmissibleAbsValues = extendAbsValues K L :=
  (rfl)

variable {L} in
/-- The archimedean members of the extended family are the absolute values of `L` whose restriction
to `K` is an archimedean member of the family of `K`. -/
theorem mem_archAbsVal_extend {u : AbsoluteValue L ℝ} :
    u ∈ (extend K L).archAbsVal ↔ u.under K ∈ (archAbsVal : Multiset (AbsoluteValue K ℝ)) :=
  mem_archAbsVal_extendAbsValues L

variable {L} in
/-- The nonarchimedean members of the extended family are the normalized extensions to `L` of the
nonarchimedean members of the family of `K`. -/
theorem mem_nonarchAbsVal_extend {u : AbsoluteValue L ℝ} :
    u ∈ (extend K L).nonarchAbsVal ↔
      ∃ v, ∃ hv : v ∈ (nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ∃ P : MaximalSpectrum (v.Completion ⊗[K] L),
          normalizedExtension (isNonarchimedean v hv) P = u := by
  rw [toAdmissibleAbsValues_extend, nonarchAbsVal_extendAbsValues]
  refine ⟨fun ⟨⟨v, P⟩, h⟩ ↦ ⟨v, v.property, P, ?_⟩, fun ⟨v, hv, P, h⟩ ↦ ⟨⟨⟨v, hv⟩, P⟩, ?_⟩⟩
  · rw [← h, extendNonarch_mk]
  · rw [← h, extendNonarch_mk]

variable {L} in
/-- **Restriction of an archimedean member of the extended family.** An archimedean member of the
family of `L` restricts on `K` to an archimedean member of the family of `K`; its local degree is
recorded as a multiplicity instead. -/
theorem extend_restrict_of_mem_archAbsVal {u : AbsoluteValue L ℝ}
    (hu : u ∈ (extend K L).archAbsVal) :
    ∃ v ∈ (archAbsVal : Multiset (AbsoluteValue K ℝ)), ∀ a : K, u (algebraMap K L a) = v a :=
  ⟨u.under K, mem_archAbsVal_extend.mp hu, fun a ↦ by rw [under_apply]⟩

variable {L} in
/-- **Restriction of a nonarchimedean member of the extended family.** A nonarchimedean member of
the family of `L` comes from a nonarchimedean member `v` of the family of `K` and a maximal ideal
`P` of `K_v ⊗[K] L`, and restricts on `K` to `v` raised to the local degree `[L_P : K_v]`. -/
theorem extend_restrict_of_mem_nonarchAbsVal {u : AbsoluteValue L ℝ}
    (hu : u ∈ (extend K L).nonarchAbsVal) :
    ∃ v ∈ (nonarchAbsVal : Set (AbsoluteValue K ℝ)),
      ∃ P : MaximalSpectrum (v.Completion ⊗[K] L), ∀ a : K,
        u (algebraMap K L a) = v a ^ finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) := by
  obtain ⟨v, hv, P, rfl⟩ := mem_nonarchAbsVal_extend.mp hu
  exact ⟨v, hv, P, normalizedExtension_algebraMap _ P⟩

/-- Extending the family of a generalized global field `K` to `K` itself gives back the family. -/
@[simp]
theorem extend_self : extend K K = ‹GeneralizedGlobalField K› := by
  refine ext (fun v ↦ by rw [mem_archAbsVal_extend, under_self])
    (Set.ext fun v ↦ mem_nonarchAbsVal_extend.trans
      ⟨?_, fun hv ↦ ⟨v, hv, Classical.arbitrary _, normalizedExtension_self _ _⟩⟩)
  rintro ⟨v, hv, P, rfl⟩
  rwa [normalizedExtension_self]

/-- **Extension of generalized global fields is transitive.** For finite extensions `L' / L / K`,
extending the family of `K` to `L` and then to `L'` gives the same generalized global field as
extending it to `L'` at once. -/
@[simp]
theorem extend_trans (L' : Type*) [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
    [FiniteDimensional K L'] [FiniteDimensional L L'] :
    (letI := extend K L; extend L L') = extend K L' := by
  let := extend K L
  refine ext (fun u ↦ ?_) (Set.ext fun u ↦ ?_)
  · rw [mem_archAbsVal_extend, mem_archAbsVal_extend, mem_archAbsVal_extend, under_under]
  -- Above each nonarchimedean `v` of `K`, this is the transitivity of normalized extensions.
  have key (v : AbsoluteValue K ℝ) (hv : v ∈ nonarchAbsVal) :=
    have := isGeometricallyReduced_completion hv
    Set.ext_iff.mp (range_normalizedExtension_normalizedExtension (L := L)
      (isNonarchimedean v hv) L' (isNontrivial_of_mem_nonarchAbsVal hv)) u
  rw [mem_nonarchAbsVal_extend, mem_nonarchAbsVal_extend]
  constructor
  · rintro ⟨w, hw, Q, hQ⟩
    obtain ⟨v, hv, P, rfl⟩ := mem_nonarchAbsVal_extend.mp hw
    exact ⟨v, hv, (key v hv).mp ⟨⟨P, Q⟩, hQ⟩⟩
  · rintro ⟨v, hv, Q', hQ'⟩
    obtain ⟨⟨P, Q⟩, hQ⟩ := (key v hv).mpr ⟨Q', hQ'⟩
    exact ⟨_, mem_nonarchAbsVal_extend.mpr ⟨v, hv, P, rfl⟩, Q, hQ⟩

end Height.GeneralizedGlobalField
