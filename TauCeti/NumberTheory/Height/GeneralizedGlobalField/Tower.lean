/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension
import all Mathlib.NumberTheory.Height.Basic
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Heights in a tower of extensions of a generalized global field

Let `K` be a generalized global field and `L' / L / K` finite extensions, each equipped with the
family of places extended from `K` (`Height.GeneralizedGlobalField.extendAbsValues`). For a tuple
`x` of elements of `L`, the height of its image in `L'` is the height of `x` raised to `[L' : L]`
(`Height.GeneralizedGlobalField.mulHeight_algebraMap_of_isScalarTower`), and its logarithmic height
is multiplied by `[L' : L]`
(`Height.GeneralizedGlobalField.logHeight_algebraMap_of_isScalarTower`). Dividing the logarithmic
height in `L` by `[L : K]` therefore gives a number that does not depend on the field `L` containing
the coordinates: this is the field independence of the normalized height over an algebraic
extension of `K`.

The comparison is made place by place of `K`, grouping the places of `L'` by the place of `L` below
them:

* Above an archimedean place `v` of `K`, the archimedean places of `L'` restrict to those of `L`,
  and the local degrees `m_{w'} / m_{v₀}` of the places `w'` above a place `w` of `L` add up to
  `[L' : L]` times the local degree `m_w / m_{v₀}` of `w`
  (`Height.GeneralizedGlobalField.prod_map_under_extendArch`).
* Above a nonarchimedean place `v` of `K`, the normalized places of `L'` and `L` are powers of the
  extensions of `v` by the local degrees over `K_v`, and the local degrees above a place of `L` add
  up to its local degree times `[L' : L]` (`AbsoluteValue.prod_under_extension_pow_finrank`). This
  uses that the completed tensor products are reduced, which holds since the completions of a
  generalized global field are separable over it.

We use `import all` for Mathlib's private finite support lemma
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9, Remarks 9.1–9.2.
-/

public section

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues AbsoluteValue NumberField Module

open scoped TensorProduct

variable {K : Type*} [Field K] (L L' : Type*) [Field L] [Field L'] [Algebra K L] [Algebra K L']
  [Algebra L L'] [IsScalarTower K L L'] [FiniteDimensional K L] [FiniteDimensional K L']
  {ι : Type*}

/-- **Grouping the archimedean places of `L'` by their restriction to `L`.** Above an absolute
value `v` of `K`, a product over the archimedean absolute values `w` of `L'`, counted with
their local degrees, of `f (w.under L)` is the corresponding product over `L` raised to
`[L' : L]`. -/
theorem prod_map_under_extendArch {M : Type*} [CommMonoid M] (v : AbsoluteValue K ℝ)
    (f : AbsoluteValue L ℝ → M) :
    ((extendArch L' v).map fun w ↦ f (w.under L)).prod =
      ((extendArch L v).map f).prod ^ finrank L L' := by
  classical
  by_cases hv : IsNonarchimedean v
  · simp [extendArch_of_isNonarchimedean _ hv]
  have : FiniteDimensional L L' := .right K L L'
  let v₀ := v.infinitePlace hv
  let := (InfinitePlace.finite_placesOver (F := L) v₀).fintype
  let := (InfinitePlace.finite_placesOver (F := L') v₀).fintype
  -- The restriction of `archExtension hv w'` to `L` is `archExtension hv` of the restriction of
  -- `w'`, which lies over `v₀` when `w'` does.
  have hunder (w' : InfinitePlace L') :
      (archExtension hv w').under L = archExtension hv (w'.comap (algebraMap L L')) :=
    AbsoluteValue.ext fun _ ↦ by simp
  have hmaps (w' : InfinitePlace L') (hw' : w' ∈ (v₀.placesOver L').toFinset) :
      w'.comap (algebraMap L L') ∈ (v₀.placesOver L).toFinset := by
    rw [Set.mem_toFinset, InfinitePlace.mem_placesOver,
      InfinitePlace.liesOver_iff_comap_eq] at hw' ⊢
    rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq, hw']
  rw [extendArch_of_not_isNonarchimedean L hv, extendArch_of_not_isNonarchimedean L' hv]
  simp only [Multiset.map_bind, Multiset.prod_bind, Multiset.map_replicate,
    Multiset.prod_replicate, hunder]
  rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod,
    Set.Finite.toFinset_eq_toFinset, Set.Finite.toFinset_eq_toFinset, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have : w.LiesOver v₀ := by simpa using hw
  let := (InfinitePlace.finite_placesOver (F := L') w).fintype
  -- The places of `L'` over `w` are those over `v₀` restricting to `w`, and their local degrees
  -- over `v₀` add up to `[L' : L]` times the local degree of `w`.
  have hfib : {w' ∈ (v₀.placesOver L').toFinset | w'.comap (algebraMap L L') = w} =
      (w.placesOver L').toFinset := by
    ext w'
    simp only [Finset.mem_filter, Set.mem_toFinset, InfinitePlace.mem_placesOver,
      ← InfinitePlace.liesOver_iff_comap_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨LiesOver.trans v₀.val w.val w'.val, h⟩⟩
  rw [Finset.prod_congr rfl fun w' hw' ↦ by rw [(Finset.mem_filter.mp hw').2], hfib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  refine Nat.eq_of_mul_eq_mul_left (InfinitePlace.mult_pos (w := v₀)) ?_
  rw [Finset.mul_sum, ← mul_assoc, InfinitePlace.mult_mul_div_mult_of_liesOver w v₀,
    ← InfinitePlace.sum_mult_eq_mult_mul_finrank L' w]
  refine Finset.sum_congr rfl fun w' hw' ↦ ?_
  have : w'.LiesOver w := by simpa using hw'
  have : w'.LiesOver v₀ := LiesOver.trans v₀.val w.val w'.val
  exact InfinitePlace.mult_mul_div_mult_of_liesOver w' v₀

/-- Above a nonarchimedean member `v` of the family of `K` with `v.Completion ⊗[K] L'` reduced, the
product of the local suprema of the image of a tuple from `L` over the places of `L'` is the product
over the places of `L` of the local suprema raised to `[L' : L]`. -/
theorem finprod_extendNonarch_iSup_algebraMap_of_isScalarTower [AdmissibleAbsValues K]
    (v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ))) [IsReduced (v.val.Completion ⊗[K] L')]
    (x : ι → L) :
    ∏ᶠ Q : MaximalSpectrum (v.val.Completion ⊗[K] L'),
        ⨆ i, extendNonarch ⟨v, Q⟩ (algebraMap L L' (x i)) =
      ∏ᶠ P : MaximalSpectrum (v.val.Completion ⊗[K] L),
        (⨆ i, extendNonarch ⟨v, P⟩ (x i)) ^ finrank L L' := by
  have hv := isNonarchimedean _ v.property
  have : IsArtinianRing (v.val.Completion ⊗[K] L) := .of_finite v.val.Completion _
  have : IsArtinianRing (v.val.Completion ⊗[K] L') := .of_finite v.val.Completion _
  let := Fintype.ofFinite (MaximalSpectrum (v.val.Completion ⊗[K] L))
  let := Fintype.ofFinite (MaximalSpectrum (v.val.Completion ⊗[K] L'))
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  -- Both sides are products of powers of the local suprema for the extensions of `v`.
  have hL' (Q : MaximalSpectrum (v.val.Completion ⊗[K] L')) :
      ⨆ i, extendNonarch ⟨v, Q⟩ (algebraMap L L' (x i)) =
        (⨆ i, (extension hv Q).under L (x i)) ^
          finrank v.val.Completion (v.val.Completion ⊗[K] L' ⧸ Q.asIdeal) := by
    simp only [extendNonarch_apply, normalizedExtension_apply, under_apply]
    exact (Real.iSup_pow_of_ne_zero (fun i ↦ (extension hv Q).nonneg _) finrank_pos.ne').symm
  have hL (P : MaximalSpectrum (v.val.Completion ⊗[K] L)) :
      (⨆ i, extendNonarch ⟨v, P⟩ (x i)) ^ finrank L L' =
        (⨆ i, extension hv P (x i)) ^
          (finrank v.val.Completion (v.val.Completion ⊗[K] L ⧸ P.asIdeal) * finrank L L') := by
    simp only [extendNonarch_apply, normalizedExtension_apply]
    rw [← Real.iSup_pow_of_ne_zero (fun i ↦ (extension hv P).nonneg _) finrank_pos.ne', pow_mul]
  simp only [hL', hL]
  exact prod_under_extension_pow_finrank hv L' fun u ↦ ⨆ i, u (x i)

variable [GeneralizedGlobalField K] [Finite ι]

/-- **Heights in a tower.** For finite extensions `L' / L / K` of a generalized global field, with
the places extended from `K`, the multiplicative height in `L'` of the image of a tuple from `L` is
its multiplicative height in `L` raised to `[L' : L]`. -/
theorem mulHeight_algebraMap_of_isScalarTower (x : ι → L) :
    (letI := extendAbsValues K L'; mulHeight (algebraMap L L' ∘ x)) =
      (letI := extendAbsValues K L; mulHeight x) ^ finrank L L' := by
  let := extendAbsValues K L
  let := extendAbsValues K L'
  by_cases hx : x = 0
  · simp [hx, Function.comp_def]
  have hx' : algebraMap L L' ∘ x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero (algebraMap L L')).mpr hi⟩
  rw [mulHeight_eq hx', mulHeight_eq hx, mul_pow]
  congr 1
  · rw [archAbsVal_extendAbsValues, archAbsVal_extendAbsValues, Multiset.map_bind,
      Multiset.prod_bind, Multiset.map_bind, Multiset.prod_bind, ← Multiset.prod_map_pow]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ ?_)
    exact prod_map_under_extendArch L L' v fun u ↦ ⨆ i, u (x i)
  · have hfin := hasFiniteMulSupport_iSup_nonarchAbsVal hx
    rw [finprod_pow hfin,
      finprod_nonarchAbsVal_extendAbsValues (K := K) L' (fun w ↦ ⨆ i, w ((algebraMap L L' ∘ x) i))
        (hasFiniteMulSupport_iSup_nonarchAbsVal hx'),
      finprod_nonarchAbsVal_extendAbsValues (K := K) L (fun w ↦ (⨆ i, w (x i)) ^ finrank L L')
        (hfin.pow _)]
    refine finprod_congr fun v ↦ ?_
    have := isGeometricallyReduced_completion v.property
    have : IsReduced (v.val.Completion ⊗[K] L') :=
      TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L'
    exact finprod_extendNonarch_iSup_algebraMap_of_isScalarTower L L' v x

/-- **Heights in a tower.** For finite extensions `L' / L / K` of a generalized global field, with
the places extended from `K`, the logarithmic height in `L'` of the image of a tuple from `L` is
`[L' : L]` times its logarithmic height in `L`. -/
theorem logHeight_algebraMap_of_isScalarTower (x : ι → L) :
    (letI := extendAbsValues K L'; logHeight (algebraMap L L' ∘ x)) =
      finrank L L' * (letI := extendAbsValues K L; logHeight x) := by
  simp only [logHeight_eq_log_mulHeight, mulHeight_algebraMap_of_isScalarTower, Real.log_pow]

end Height.GeneralizedGlobalField
