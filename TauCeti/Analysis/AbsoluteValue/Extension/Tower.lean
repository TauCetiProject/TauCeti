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

/-!
# Normalized extensions of an absolute value in towers

Let `v` be a nonarchimedean absolute value of a field `K` with completion `K_v`, and `L' / L / K`
finite extensions. If `K_v ⊗[K] L` is reduced, the normalized absolute values
`AbsoluteValue.normalizedExtension hv P` of `L` above `v` multiply at `y` to `v (N_{L/K} y)`
(`AbsoluteValue.prod_normalizedExtension`), and if `v` is also nontrivial, this local norm formula
characterizes them among representatives of the equivalence classes above `v`
(`AbsoluteValue.eq_normalizedExtension_of_prod_eq`).

Suppose that `v` is nontrivial and that `K_v` is geometrically reduced over `K`, so that all the
base changes in question are reduced. With the transitivity of the norm, the characterization shows
that normalized extensions are transitive in towers: normalizing over `L` the extensions to `L'` of
the normalized extensions of `v` to `L` gives the normalized extensions of `v` to `L'`.

## Main results

* `AbsoluteValue.range_normalizedExtension_normalizedExtension`: transitivity in towers, for a
  nontrivial nonarchimedean `v` whose completion is geometrically reduced over `K`.
-/

public section

open Module

open scoped TensorProduct

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

variable {L : Type*} [Field L] [Algebra K L]

variable [FiniteDimensional K L] (hv : IsNonarchimedean v)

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
  simpa only [n, funext key, Function.comp_def] using
    e.surjective.range_comp (normalizedExtension hv)

end Tower

end AbsoluteValue
