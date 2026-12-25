/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Extension.GeometricallyReduced
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.Artinian.EquivPi

/-!
# Extensions of a nonarchimedean absolute value in towers

Let `v` be a nonarchimedean absolute value of a field `K` with completion `K_v`, and `L' / L / K`
finite extensions.

Every extension of `v` to `L'` restricts to one of the extensions `AbsoluteValue.extension hv P` of
`v` to `L`, so products over the extensions to `L'` can be grouped by their restrictions to `L`
(`AbsoluteValue.prod_under_extension_pow_finrank_eq_prod_pow_sum`). When `K_v ⊗[K] L'` is reduced,
the local norm formulas over `L'` and over `L` and the transitivity of norms,
`v (N_{L'/K} y) = v (N_{L/K} y) ^ [L' : L]` for `y ∈ L`, compare such products. By weak
approximation (`AbsoluteValue.exists_extension_apply_eq_ite`) the extensions to `L` can be separated
in this identity, so the local degrees `[L'_Q : K_v]` of the extensions to `L'` restricting to the
extension at `P` add up to `[L_P : K_v] [L' : L]`
(`AbsoluteValue.sum_finrank_quotient_eq_finrank_quotient_mul_finrank`). The two statements together
give `AbsoluteValue.prod_under_extension_pow_finrank`.

If `K_v ⊗[K] L` is reduced, the normalized absolute values
`AbsoluteValue.normalizedExtension hv P` of `L` above `v` multiply at `y` to `v (N_{L/K} y)`
(`AbsoluteValue.prod_normalizedExtension`), and if `v` is also nontrivial, this local norm formula
characterizes them among representatives of the equivalence classes above `v`
(`AbsoluteValue.eq_normalizedExtension_of_prod_eq`).

Suppose that `v` is nontrivial and that `K_v` is geometrically reduced over `K`, so that all the
base changes in question are reduced. With the transitivity of the norm, the characterization shows
that normalized extensions are transitive in towers: normalizing over `L` the extensions to `L'` of
the normalized extensions of `v` to `L` gives the normalized extensions of `v` to `L'`.

## Main results

* `AbsoluteValue.sum_finrank_quotient_eq_finrank_quotient_mul_finrank`: if `K_v ⊗[K] L'` is reduced,
  the local degrees above an extension to `L` add up to its local degree times `[L' : L]`.
* `AbsoluteValue.prod_under_extension_pow_finrank_eq_prod_pow_sum`,
  `AbsoluteValue.prod_under_extension_pow_finrank`: grouping the extensions to `L'` by their
  restrictions to `L`.
* `AbsoluteValue.range_normalizedExtension_normalizedExtension`: transitivity in towers, for a
  nontrivial nonarchimedean `v` whose completion is geometrically reduced over `K`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §8.
-/

public section

open Module

open scoped TensorProduct

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

variable (hv : IsNonarchimedean v) (P : MaximalSpectrum (v.Completion ⊗[K] L))

variable (L' : Type*) [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
  [FiniteDimensional K L']

/-! ### Local degrees -/

section LocalDegrees

attribute [local instance] Ideal.Quotient.field

/-- **Grouping the extensions to `L'` by their restriction to `L`.** A product over the maximal
ideals `Q` of `v.Completion ⊗[K] L'` of `f ((extension hv Q).under L) ^ [L'_Q : K_v]` is the
product over the maximal ideals `P` of `v.Completion ⊗[K] L` of `f (extension hv P)` raised to the
sum of the local degrees `[L'_Q : K_v]` of the `Q` whose extension lies over `extension hv P`. -/
theorem prod_under_extension_pow_finrank_eq_prod_pow_sum
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))]
    [∀ P : MaximalSpectrum (v.Completion ⊗[K] L), DecidablePred
      fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦ (extension hv Q).LiesOver (extension hv P)]
    {M : Type*} [CommMonoid M] (f : AbsoluteValue L ℝ → M) :
    ∏ Q : MaximalSpectrum (v.Completion ⊗[K] L'),
        f ((extension hv Q).under L) ^ finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      ∏ P : MaximalSpectrum (v.Completion ⊗[K] L), f (extension hv P) ^
        ∑ Q with (extension hv Q).LiesOver (extension hv P),
          finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) := by
  classical
  -- The maximal ideal of `v.Completion ⊗[K] L` below each `Q`.
  choose below hbelow using fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦
    exists_extension_eq hv ((extension hv Q).under L)
  simp_rw [← hbelow]
  rw [← Finset.prod_fiberwise Finset.univ below]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2],
    Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun Q _ ↦ ?_) fun _ _ ↦ rfl
  rw [liesOver_iff, ← hbelow, extension_inj]

/-- **Local degrees in a tower.** Let `L' / L / K` be finite extensions with
`v.Completion ⊗[K] L'` reduced, and let `P` be a maximal ideal of `v.Completion ⊗[K] L`. The local
degrees `[L'_Q : K_v]` of the maximal ideals `Q` of `v.Completion ⊗[K] L'` whose extension of `v`
lies over the extension attached to `P` add up to `[L_P : K_v] [L' : L]`. -/
theorem sum_finrank_quotient_eq_finrank_quotient_mul_finrank [IsReduced (v.Completion ⊗[K] L')]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [DecidablePred fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦
      (extension hv Q).LiesOver (extension hv P)] :
    ∑ Q with (extension hv Q).LiesOver (extension hv P),
        finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) * finrank L L' := by
  -- `v.Completion ⊗[K] L` embeds in `v.Completion ⊗[K] L'`, so it is reduced too.
  have : IsReduced (v.Completion ⊗[K] L) := isReduced_of_injective
    (Algebra.TensorProduct.map (AlgHom.id K v.Completion) (IsScalarTower.toAlgHom K L L')).toRingHom
    (Module.Flat.lTensor_preserves_injective_linearMap (M := v.Completion)
      (IsScalarTower.toAlgHom K L L').toLinearMap (algebraMap L L').injective)
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have := Fintype.ofFinite (MaximalSpectrum (v.Completion ⊗[K] L))
  classical
  -- The local degrees above each `P`, and the identity they satisfy at every `y ∈ L`: by the local
  -- norm formulas over `L'` and over `L`, both products are
  -- `v (N_{L'/K} y) = v (N_{L/K} y) ^ [L' : L]`.
  set a : MaximalSpectrum (v.Completion ⊗[K] L) → ℕ := fun P ↦
    ∑ Q with (extension hv Q).LiesOver (extension hv P),
      finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal)
  set n : MaximalSpectrum (v.Completion ⊗[K] L) → ℕ := fun P ↦
    finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal)
  have key (y : L) :
      ∏ P, extension hv P y ^ a P = ∏ P, extension hv P y ^ (n P * finrank L L') := by
    have h := prod_extension_pow_finrank hv (algebraMap L L' y)
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, map_pow,
      ← prod_extension_pow_finrank hv y, ← Finset.prod_pow] at h
    simp_rw [← pow_mul] at h
    rw [← h]
    exact (prod_under_extension_pow_finrank_eq_prod_pow_sum hv L' fun u ↦ u y).symm
  by_cases hnt : v.IsNontrivial
  · -- Evaluate `key` at an element `y` with `extension hv P y = v c < 1` and with
    -- `extension hv P' y = 1` at every other `P'`; then `v c ^ a P = v c ^ (n P * [L' : L])`.
    obtain ⟨c, hc0, hc1⟩ := hnt.exists_abv_lt_one
    obtain ⟨y, hy⟩ := exists_extension_apply_eq_ite hv P hc0
    have h := key y
    simp only [hy, ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    convert pow_right_injective₀ (v.pos hc0) hc1.ne h
  · -- Over a trivial `v`, `v.Completion ⊗[K] L` and `v.Completion ⊗[K] L'` have one maximal ideal.
    have := subsingleton_maximalSpectrum_of_not_isNontrivial (L := L) hnt
    have := subsingleton_maximalSpectrum_of_not_isNontrivial (L := L') hnt
    have hall (Q : MaximalSpectrum (v.Completion ⊗[K] L')) :
        (extension hv Q).LiesOver (extension hv P) := by
      obtain ⟨P', hP'⟩ := exists_extension_eq hv ((extension hv Q).under L)
      rw [liesOver_iff, ← hP', Subsingleton.elim P' P]
    simp only [hall, Finset.sum_filter, ↓reduceIte]
    -- Both sides are computed from the tower law `[L' : K] = [L : K] [L' : L]`.
    calc ∑ Q : MaximalSpectrum (v.Completion ⊗[K] L'), finrank v.Completion (_ ⧸ Q.asIdeal)
        = finrank K L' := by
          rw [IsArtinianRing.sum_finrank_quotient_maximalSpectrum, Module.finrank_baseChange]
      _ = (∑ P' : MaximalSpectrum (v.Completion ⊗[K] L), finrank v.Completion (_ ⧸ P'.asIdeal)) *
            finrank L L' := by
          rw [IsArtinianRing.sum_finrank_quotient_maximalSpectrum, Module.finrank_baseChange,
            Module.finrank_mul_finrank]
      _ = _ := by rw [Fintype.sum_subsingleton _ P]

/-- **Grouping the extensions to `L'` by their restriction to `L`.** If `v.Completion ⊗[K] L'` is
reduced, a product over the maximal ideals `Q` of `v.Completion ⊗[K] L'` of
`f ((extension hv Q).under L) ^ [L'_Q : K_v]` is the product over the maximal ideals `P` of
`v.Completion ⊗[K] L` of `f (extension hv P) ^ ([L_P : K_v] [L' : L])`. -/
theorem prod_under_extension_pow_finrank [IsReduced (v.Completion ⊗[K] L')]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] {M : Type*} [CommMonoid M]
    (f : AbsoluteValue L ℝ → M) :
    ∏ Q : MaximalSpectrum (v.Completion ⊗[K] L'),
        f ((extension hv Q).under L) ^ finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      ∏ P : MaximalSpectrum (v.Completion ⊗[K] L),
        f (extension hv P) ^ (finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) *
          finrank L L') := by
  classical
  rw [prod_under_extension_pow_finrank_eq_prod_pow_sum hv L' f]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [sum_finrank_quotient_eq_finrank_quotient_mul_finrank hv P L']

end LocalDegrees

/-! ### Transitivity of normalized extensions -/

section Transitivity

variable [FiniteDimensional L L']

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
  simpa only [n, funext key, Function.comp_def] using
    e.surjective.range_comp (normalizedExtension hv)

end Transitivity

end AbsoluteValue
