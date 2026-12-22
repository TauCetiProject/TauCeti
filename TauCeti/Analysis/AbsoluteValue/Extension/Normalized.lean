/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Extension.GeometricallyReduced
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# Normalized extensions of an absolute value

Let `v` be a nonarchimedean absolute value of a field `K` and `L / K` a finite extension. The
normalized absolute values `AbsoluteValue.normalizedExtension hv P` of `L` above `v` multiply at
`y` to `v (N_{L/K} y)` (`AbsoluteValue.prod_normalizedExtension`). This file shows that this local
norm formula characterizes their normalization, and deduces that they are transitive in towers:
for `L' / L / K`, normalizing over `L` the extensions to `L'` of the normalized extensions of `v`
to `L` gives the normalized extensions of `v` to `L'`.

It also shows that the values of the normalized extensions are values of `v`, so that they are
discrete if `v` is.

## Main results

* `AbsoluteValue.eq_normalizedExtension_of_prod_eq`: representatives of the equivalence classes of
  absolute values of `L` above `v` that satisfy the local norm formula are the normalized
  extensions.
* `AbsoluteValue.range_normalizedExtension_normalizedExtension`: transitivity in towers.
* `AbsoluteValue.normalizedExtension_self`: the normalized extension of `v` to `K` is `v`.
* `AbsoluteValue.exists_apply_eq_normalizedExtension`: every value of a normalized extension of `v`
  is a value of `v`.
-/

public section

open Module

open scoped TensorProduct

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- Every element of the completion at a nonarchimedean absolute value `v` has the same absolute
value as some element of the field. -/
theorem exists_apply_eq_norm_completion (hv : IsNonarchimedean v) (z : v.Completion) :
    ∃ a : K, v a = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp⟩
  have := hv.isUltrametricDist_completion
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (Completion.denseRange_coe v) z _ (norm_pos_iff.2 hz)
  refine ⟨a.ofAbs, ?_⟩
  rw [dist_eq_norm, sub_eq_add_neg] at ha
  rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (ha.trans_le (le_max_left _ _)), norm_neg,
    Completion.norm_coe]

variable {L : Type*} [Field L] [Algebra K L]

/-- Equivalent absolute values of `L` lying over the same nontrivial absolute value are equal. -/
theorem IsEquiv.eq_of_liesOver (hv : v.IsNontrivial) {u w : AbsoluteValue L ℝ} [u.LiesOver v]
    [w.LiesOver v] (h : u.IsEquiv w) : u = w := by
  obtain ⟨a, ha, ha1⟩ := hv
  exact h.eq_of_apply_eq (x := algebraMap K L a) (by simpa using ha)
    (by rwa [LiesOver.apply_algebraMap v])
    (by rw [LiesOver.apply_algebraMap v, LiesOver.apply_algebraMap v])

variable [FiniteDimensional K L] (hv : IsNonarchimedean v)

/-- Every value of a normalized extension of `v` is a value of `v`. -/
theorem exists_apply_eq_normalizedExtension (P : MaximalSpectrum (v.Completion ⊗[K] L)) (y : L) :
    ∃ a : K, v a = normalizedExtension hv P y := by
  rw [normalizedExtension_apply_eq_norm]
  exact exists_apply_eq_norm_completion hv _

/-- The normalized extension of `v` to `K` itself is `v`. -/
@[simp]
theorem normalizedExtension_self (P : MaximalSpectrum (v.Completion ⊗[K] K)) :
    normalizedExtension hv P = v := by
  have h : finrank v.Completion (v.Completion ⊗[K] K ⧸ P.asIdeal) = 1 := by
    refine le_antisymm ?_ Module.finrank_pos
    calc finrank v.Completion (v.Completion ⊗[K] K ⧸ P.asIdeal)
        ≤ finrank v.Completion (v.Completion ⊗[K] K) :=
          LinearMap.finrank_le_finrank_of_surjective
            (f := (Ideal.Quotient.mkₐ v.Completion P.asIdeal).toLinearMap)
            Ideal.Quotient.mk_surjective
      _ = 1 := by rw [Module.finrank_baseChange, finrank_self]
  ext a
  simpa [h] using normalizedExtension_algebraMap hv P a

/-- **The local norm formula characterizes the normalized extensions.** Let `u P` be an absolute
value of `L` equivalent to `AbsoluteValue.extension hv P`, for each maximal ideal `P` of
`v.Completion ⊗[K] L`. If `∏_P u P y = v (N_{L/K} y)` for every `y`, then every `u P` is the
normalized extension of `v` attached to `P`. -/
theorem eq_normalizedExtension_of_prod_eq [IsReduced (v.Completion ⊗[K] L)]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] (hnt : v.IsNontrivial)
    {u : MaximalSpectrum (v.Completion ⊗[K] L) → AbsoluteValue L ℝ}
    (hu : ∀ P, (u P).IsEquiv (extension hv P))
    (hprod : ∀ y, ∏ P, u P y = v (Algebra.norm K y))
    (P : MaximalSpectrum (v.Completion ⊗[K] L)) : u P = normalizedExtension hv P := by
  classical
  -- Compare the two norm formulas at an element that is a unit at every `Q ≠ P`, but not at `P`.
  obtain ⟨c, hc0, hc1⟩ := hnt
  obtain ⟨y, hy⟩ := exists_extension_apply_eq_ite hv P hc0
  have hone (Q) (hQ : Q ≠ P) : extension hv Q y = 1 := by rw [hy, ite_eq_right hQ]
  have hP : extension hv P y = v c := by rw [hy, ite_eq_left rfl]
  have hy0 : y ≠ 0 := (extension hv P).ne_zero_iff.mp (hP ▸ v.ne_zero hc0)
  refine ((hu P).trans (isEquiv_normalizedExtension hv P)).eq_of_apply_eq hy0
    (by rwa [Ne, (hu P).eq_one_iff, hP]) ?_
  calc u P y = ∏ Q, u Q y :=
        (Fintype.prod_eq_single P fun Q hQ ↦ (hu Q).eq_one_iff.mpr (hone Q hQ)).symm
    _ = ∏ Q, normalizedExtension hv Q y := by rw [hprod, prod_normalizedExtension]
    _ = normalizedExtension hv P y := Fintype.prod_eq_single P fun Q hQ ↦ by
        rw [normalizedExtension_apply, hone Q hQ, one_pow]

section Tower

variable (L' : Type*) [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
  [FiniteDimensional K L'] [FiniteDimensional L L']

/-- Every absolute value of `L'` above a normalized extension `n_P` of `v` to `L` is equivalent to
an absolute value of `L'` above `v` whose restriction to `L` is the extension of `v` attached to
`P`. -/
private theorem exists_isEquiv_extension (P : MaximalSpectrum (v.Completion ⊗[K] L))
    (Q : MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L')) :
    ∃ Q' : MaximalSpectrum (v.Completion ⊗[K] L'),
      (extension hv Q').under L = extension hv P ∧
      (extension (isNonarchimedean_normalizedExtension hv P) Q).IsEquiv (extension hv Q') := by
  have hd : 0 < finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) := Module.finrank_pos
  set E := extension (isNonarchimedean_normalizedExtension hv P) Q
  -- The root of `E` of order the local degree of `P` restricts to `extension hv P` on `L`.
  let w := E.nonarchRpow (isNonarchimedean_extension _ Q) (inv_pos.mpr (Nat.cast_pos.mpr hd))
  have hw : w.under L = extension hv P := AbsoluteValue.ext fun y ↦ by
    rw [under_apply, nonarchRpow_apply, extension_algebraMap, normalizedExtension_apply,
      Real.pow_rpow_inv_natCast ((extension hv P).nonneg y) hd.ne']
  have : w.LiesOver v := (under_liesOver_iff L).mp (hw ▸ inferInstance)
  obtain ⟨Q', hQ'⟩ := exists_extension_eq hv w
  exact ⟨Q', by rw [hQ', hw], hQ' ▸ isEquiv_nonarchRpow _ _ _⟩

/-- The absolute values of `L'` above the normalized extensions of `v` to `L` correspond to the
absolute values of `L'` above `v`, up to equivalence. -/
private theorem exists_equiv_isEquiv_extension (hnt : v.IsNontrivial) :
    ∃ e : (Σ P : MaximalSpectrum (v.Completion ⊗[K] L),
        MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L')) ≃
          MaximalSpectrum (v.Completion ⊗[K] L'),
      ∀ i, (extension (isNonarchimedean_normalizedExtension hv i.fst) i.snd).IsEquiv
        (extension hv (e i)) := by
  have hnt' (P : MaximalSpectrum (v.Completion ⊗[K] L)) : (normalizedExtension hv P).IsNontrivial :=
    (isEquiv_normalizedExtension hv P).isNontrivial_congr.mp
      ((isNontrivial_iff_of_liesOver _ v).mpr hnt)
  choose f hf hf' using fun i : Σ P : MaximalSpectrum (v.Completion ⊗[K] L),
    MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L') ↦
      exists_isEquiv_extension hv L' i.fst i.snd
  have hinj : Function.Injective f := by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
    obtain rfl : P = P' := extension_injective hv <| by
      rw [← hf ⟨P, Q⟩, ← hf ⟨P', Q'⟩, h]
    obtain rfl : Q = Q' := extension_injective (isNonarchimedean_normalizedExtension hv P) <|
      ((hf' ⟨P, Q⟩).trans (h ▸ (hf' ⟨P, Q'⟩).symm)).eq_of_liesOver (hnt' P)
    rfl
  have hsurj : Function.Surjective f := fun Q' ↦ by
    obtain ⟨P, hP⟩ := exists_extension_eq hv ((extension hv Q').under L)
    have hd : 0 < finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) := Module.finrank_pos
    let w := (extension hv Q').nonarchRpow (isNonarchimedean_extension hv Q')
      (Nat.cast_pos.mpr hd)
    have : w.LiesOver (normalizedExtension hv P) := ⟨AbsoluteValue.ext fun y ↦ by
      rw [under_apply, nonarchRpow_apply, normalizedExtension_apply, hP, under_apply,
        Real.rpow_natCast]⟩
    obtain ⟨Q, hQ⟩ := exists_extension_eq (isNonarchimedean_normalizedExtension hv P) w
    refine ⟨⟨P, Q⟩, extension_injective hv (IsEquiv.eq_of_liesOver hnt ?_)⟩
    exact (hf' ⟨P, Q⟩).symm.trans (hQ ▸ (isEquiv_nonarchRpow _ _ _).symm)
  exact ⟨.ofBijective f ⟨hinj, hsurj⟩, hf'⟩

/-- **Normalized extensions are transitive.** Let `L' / L / K` be finite extensions and `v` a
nontrivial nonarchimedean absolute value of `K` whose completion is geometrically reduced over `K`.
The normalized extensions to `L'` of the normalized extensions of `v` to `L` are the normalized
extensions of `v` to `L'`. -/
theorem range_normalizedExtension_normalizedExtension
    [Algebra.IsGeometricallyReduced K v.Completion] (hnt : v.IsNontrivial) :
    (Set.range fun i : Σ P : MaximalSpectrum (v.Completion ⊗[K] L),
        MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L') ↦
      normalizedExtension (isNonarchimedean_normalizedExtension hv i.fst) i.snd) =
    Set.range (normalizedExtension (L := L') hv) := by
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have : IsArtinianRing (v.Completion ⊗[K] L') := .of_finite v.Completion _
  have (P : MaximalSpectrum (v.Completion ⊗[K] L)) :
      IsArtinianRing ((normalizedExtension hv P).Completion ⊗[L] L') :=
    .of_finite (normalizedExtension hv P).Completion _
  have : IsReduced (v.Completion ⊗[K] L) :=
    TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L
  have : IsReduced (v.Completion ⊗[K] L') :=
    TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L'
  have (P : MaximalSpectrum (v.Completion ⊗[K] L)) :
      IsReduced ((normalizedExtension hv P).Completion ⊗[L] L') :=
    have := isGeometricallyReduced_completion_normalizedExtension hv hnt P
    TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L'
  let := Fintype.ofFinite (MaximalSpectrum (v.Completion ⊗[K] L))
  let := Fintype.ofFinite (MaximalSpectrum (v.Completion ⊗[K] L'))
  let (P : MaximalSpectrum (v.Completion ⊗[K] L)) :=
    Fintype.ofFinite (MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L'))
  obtain ⟨e, he⟩ := exists_equiv_isEquiv_extension (L := L) hv L' hnt
  -- By transitivity of the norm, the iterated normalized extensions satisfy the norm formula.
  let n (i : Σ P : MaximalSpectrum (v.Completion ⊗[K] L),
      MaximalSpectrum ((normalizedExtension hv P).Completion ⊗[L] L')) : AbsoluteValue L' ℝ :=
    normalizedExtension (isNonarchimedean_normalizedExtension hv i.fst) i.snd
  have key (i) : n i = normalizedExtension hv (e i) := by
    have h : n (e.symm (e i)) = normalizedExtension hv (e i) :=
      eq_normalizedExtension_of_prod_eq hv hnt (u := fun Q ↦ n (e.symm Q))
        (fun Q ↦ ?_) (fun y ↦ ?_) (e i)
    · rwa [e.symm_apply_apply] at h
    · have := he (e.symm Q)
      rw [e.apply_symm_apply] at this
      exact (isEquiv_normalizedExtension _ _).symm.trans this
    · rw [e.symm.prod_comp fun i ↦ n i y, Fintype.prod_sigma, Fintype.prod_congr _ _ fun P ↦
          prod_normalizedExtension (isNonarchimedean_normalizedExtension hv P) y,
        prod_normalizedExtension, Algebra.norm_norm]
  change Set.range n = _
  rw [funext key]
  exact e.surjective.range_comp (normalizedExtension hv)

end Tower

end AbsoluteValue
