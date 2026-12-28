/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Corners.CornerChart

/-!
# Corner charts of the unit interval

The unit interval `[0, 1]` is a manifold with boundary `{0, 1}`. This file charts it near each of
its points `t` by a corner ball `[0, δ)^ι × B(0, δ)` in which the inclusion into `ℝ` is of class
`C¹` (`TauCeti.IsCornerChartAt`), with a statement that covers the interior and the two ends at
once (`TauCeti.exists_isCornerChartAt_unitInterval`): the depth coordinates are indexed by the ends
of the interval that are equal to `t`. There is none at an interior point, where `s - t` is the
transverse coordinate, and one at an end, where the distance `|s - t|` to the end is the depth and
the stratum is a point.

It is the first factor of the product charts (`TauCeti.IsCornerChartAt.exists_prod`) of the spaces
`[0, 1] × L` along which homotopies are parametrized.

## Main results

* `TauCeti.exists_isCornerChartAt_unitInterval`: a corner chart of `[0, 1]` at each point.
-/

public section

open Set Topology unitInterval
open scoped ContDiff Manifold

namespace TauCeti

/-- The corner chart of the unit interval at an interior point `t`, without depth coordinates: the
coordinate of `s` is `s - t`. -/
private theorem exists_isCornerChartAt_unitInterval_of_mem_Ioo {t : I} (ht : (t : ℝ) ∈ Ioo 0 1)
    (ι : Type*) [Fintype ι] [IsEmpty ι] :
    ∃ (O : Set I) (δ : ℝ) (χ : O ≃ₜ cornerBall ι (EuclideanSpace ℝ (Fin 1)) δ)
      (G : (ι → ℝ) × EuclideanSpace ℝ (Fin 1) → ℝ),
      IsCornerChartAt 𝓘(ℝ) χ t Subtype.val G ∧ (∀ s ∈ O, (s : ℝ) ∈ Ioo 0 1) ∧
      LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) G 0).toLinearMap :
        (ι → ℝ) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ).comp (.inr ℝ (ι → ℝ) _)) = ⊤ := by
  let ℓ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hδ : 0 < min (t : ℝ) (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
  let O : Set I := {s | |(s : ℝ) - t| < min (t : ℝ) (1 - t)}
  have hO {x : ℝ} (hx : |x - t| < min (t : ℝ) (1 - t)) : x ∈ Ioo 0 1 := by
    obtain ⟨h₀, h₁⟩ := lt_min_iff.1 hx
    exact ⟨by linarith [neg_abs_le (x - t)], by linarith [le_abs_self (x - t)]⟩
  have hball (s : cornerBall ι (EuclideanSpace ℝ (Fin 1)) (min (t : ℝ) (1 - t))) :
      |(t + ℓ.symm s.val.2 : ℝ) - t| < min (t : ℝ) (1 - t) := by
    rw [add_sub_cancel_left, ← Real.norm_eq_abs, ℓ.symm.norm_map, ← dist_zero_right]
    exact (mem_cornerBall.1 s.property).2
  let χ : O ≃ₜ cornerBall ι (EuclideanSpace ℝ (Fin 1)) (min (t : ℝ) (1 - t)) :=
    { toFun s := ⟨(isEmptyElim, ℓ (s.val - t)), mem_cornerBall.2 ⟨isEmptyElim, by
        rw [dist_zero_right, ℓ.norm_map]
        exact s.property⟩⟩
      invFun s := ⟨⟨t + ℓ.symm s.val.2, Ioo_subset_Icc_self (hO (hball s))⟩, hball s⟩
      left_inv s := by simp
      right_inv s := Subtype.ext (Prod.ext (Subsingleton.elim _ _) (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let A : (ι → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ℓ.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp (.snd ℝ _ _)
  refine ⟨O, _, χ, fun q ↦ t + A q, ⟨isOpen_lt (by fun_prop) continuous_const, ?_, ?_, ?_, ?_⟩,
    fun s ↦ hO, ?_⟩
  · simpa [O] using hδ
  · exact Prod.ext (Subsingleton.elim _ _) (by simp [χ])
  · exact (contDiff_const.add A.contDiff).contMDiff.contMDiffAt
  · intro s
    simp [χ, A]
  · have hG := (A.hasFDerivAt (x := 0)).const_add (t : ℝ) |>.hasMFDerivAt.mfderiv
    exact LinearMap.range_eq_top.2 fun x ↦ ⟨ℓ x, (congrArg
      (fun D : (ι → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ D (0, ℓ x)) hG).trans
        (ℓ.symm_apply_apply x)⟩

/-- The corner chart of the unit interval at an end `t`, with one depth coordinate: the distance
to the end. -/
private theorem exists_isCornerChartAt_unitInterval_of_end {t : I} (ht : t = 0 ∨ t = 1)
    (ι : Type*) [Fintype ι] [Unique ι] :
    ∃ (O : Set I) (χ : O ≃ₜ cornerBall ι (EuclideanSpace ℝ (Fin 0)) 1)
      (G : (ι → ℝ) × EuclideanSpace ℝ (Fin 0) → ℝ),
      IsCornerChartAt 𝓘(ℝ) χ t Subtype.val G ∧ (∀ s ∈ O, s = 0 ∨ s = 1 → s = t) ∧
      ∀ (s : O) (i : ι), s.val = t ↔ (χ s).val.1 i = 0 := by
  -- The interval is `t + ε [0, 1]` with `ε = 1` at the end `0` and `ε = -1` at the end `1`.
  obtain ⟨ε, hε, hdist, hmem, hend⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ (∀ s : I, 0 ≤ ε * (s - t)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, (t + ε * x : ℝ) ∈ I) ∧
      ∀ s : I, s = 0 ∨ s = 1 → ε * (s - t) < 1 → s = t := by
    rcases ht with rfl | rfl
    · refine ⟨1, one_mul 1, fun s ↦ by simpa using s.property.1, fun x hx ↦ ?_, ?_⟩
      · simpa using Ico_subset_Icc_self hx
      · rintro s (rfl | rfl) hs <;> simp at hs ⊢
    · refine ⟨-1, by norm_num, fun s ↦ by simpa using s.property.2, fun x hx ↦ ?_, ?_⟩
      · exact ⟨by simpa using hx.2.le, by simpa using hx.1⟩
      · rintro s (rfl | rfl) hs <;> simp at hs ⊢
  let O : Set I := {s | ε * (s - t) < 1}
  have hεε (x : ℝ) : ε * (ε * x) = x := by rw [← mul_assoc, hε, one_mul]
  let χ : O ≃ₜ cornerBall ι (EuclideanSpace ℝ (Fin 0)) 1 :=
    { toFun s := ⟨(fun _ ↦ ε * (s.val - t), 0),
        mem_cornerBall.2 ⟨fun _ ↦ ⟨hdist s, s.property⟩, by simp⟩⟩
      invFun s := ⟨⟨t + ε * s.val.1 default, hmem _ ((mem_cornerBall.1 s.property).1 default)⟩, by
        simpa [O, hεε] using ((mem_cornerBall.1 s.property).1 default).2⟩
      left_inv s := by simp [hεε]
      right_inv s := Subtype.ext (Prod.ext (funext fun i ↦ by simp [hεε, Unique.eq_default i])
        (Subsingleton.elim _ _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨O, χ, fun q ↦ t + ε * q.1 default,
    ⟨isOpen_lt (by fun_prop) continuous_const, by simp [O], ?_, ?_, ?_⟩,
    fun s hs hs' ↦ hend s hs' hs, fun s i ↦ ?_⟩
  · exact Prod.ext (funext fun _ ↦ by simp [χ]) (Subsingleton.elim _ _)
  · exact ContDiff.contMDiff (by fun_prop) |>.contMDiffAt
  · intro s
    simp [χ, hεε]
  · have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
    simp [χ, hε0, sub_eq_zero, Subtype.ext_iff]

/-- **Corner charts of the unit interval.** Near each `t`, the unit interval is homeomorphic to a
corner ball `[0, δ)^k × B(0, δ)` in `ℝ^k × ℝ^n` with `n + k = 1`, where `k` is the number of ends
of the interval equal to `t`: `k = 0` in the interior and `k = 1` at the ends.

* The only end near `t` is `t` itself, if it is one, and a point near `t` is this end exactly when
  its depth coordinate vanishes.
* In this chart the inclusion into `ℝ` is the restriction of a map `G` of class `C¹` at the centre.
  At an interior point the derivative of `G` along the stratum is onto. -/
theorem exists_isCornerChartAt_unitInterval (t : I)
    [Fintype {e : ({0, 1} : Set I) // t = e}] :
    ∃ (n : ℕ) (O : Set I) (δ : ℝ)
      (χ : O ≃ₜ cornerBall {e : ({0, 1} : Set I) // t = e} (EuclideanSpace ℝ (Fin n)) δ)
      (G : ({e : ({0, 1} : Set I) // t = e} → ℝ) × EuclideanSpace ℝ (Fin n) → ℝ),
      n + Fintype.card {e : ({0, 1} : Set I) // t = e} = 1 ∧
      IsCornerChartAt 𝓘(ℝ) χ t Subtype.val G ∧
      (∀ s ∈ O, ∀ e : ({0, 1} : Set I), s = e → t = e) ∧
      (∀ (s : O) (e : {e : ({0, 1} : Set I) // t = e}), s.val = e.val ↔ (χ s).val.1 e = 0) ∧
      ((t : ℝ) ∈ Ioo 0 1 →
        LinearMap.range (((mfderiv 𝓘(ℝ, ({e : ({0, 1} : Set I) // t = e} → ℝ) ×
          EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) G 0).toLinearMap : _ →ₗ[ℝ] ℝ).comp
            (.inr ℝ _ (EuclideanSpace ℝ (Fin n)))) = ⊤) := by
  by_cases ht : (t : ℝ) ∈ Ioo 0 1
  · have hne {s : I} (hs : (s : ℝ) ∈ Ioo 0 1) (e : ({0, 1} : Set I)) : s ≠ e := by
      rintro rfl
      obtain ⟨e, rfl | rfl⟩ := e
      · exact lt_irrefl _ hs.1
      · exact lt_irrefl _ hs.2
    have : IsEmpty {e : ({0, 1} : Set I) // t = e} := ⟨fun e ↦ hne ht _ e.property⟩
    obtain ⟨O, δ, χ, G, hχ, hO, hG⟩ := exists_isCornerChartAt_unitInterval_of_mem_Ioo ht
      {e : ({0, 1} : Set I) // t = e}
    exact ⟨1, O, δ, χ, G, by simp, hχ, fun s hs e he ↦ (hne (hO s hs) e he).elim,
      fun _ e ↦ isEmptyElim e, fun _ ↦ hG⟩
  · have ht' : t = 0 ∨ t = 1 := by
      rw [mem_Ioo, unitInterval.coe_pos, unitInterval.coe_lt_one, unitInterval.pos_iff_ne_zero,
        unitInterval.lt_one_iff_ne_one, not_and_or, not_not, not_not] at ht
      exact ht
    let : Unique {e : ({0, 1} : Set I) // t = e} :=
      { default := ⟨⟨t, ht'⟩, rfl⟩
        uniq e := Subtype.ext (Subtype.ext e.property.symm) }
    obtain ⟨O, χ, G, hχ, hO, hz⟩ := exists_isCornerChartAt_unitInterval_of_end ht'
      {e : ({0, 1} : Set I) // t = e}
    refine ⟨0, O, 1, χ, G, by simp, hχ, fun s hs e he ↦ ?_, fun s e ↦ ?_, fun h ↦ (ht h).elim⟩
    · exact (hO s hs (he ▸ e.property)).symm.trans he
    · rw [← e.property]
      exact hz s e

end TauCeti
