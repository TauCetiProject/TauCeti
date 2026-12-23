/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Colimit

import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Locally constant functions on spectra and filtered colimits of rings

The functor `CommRingCat.locallyConstantSpec Λ`, sending a ring `A` to the group of locally
constant functions `Spec A → Λ`, turns filtered colimits of rings into colimits of groups.

A locally constant function is a finite sum of indicators of clopens with constant values, and
the clopens of a spectrum are the sets `D(e)` for idempotents `e`. An idempotent of the colimit
comes from an element of a stage that becomes idempotent at a later stage, and a clopen
`V(e)` of a stage that contains the image of the spectrum of the colimit has `e` nilpotent in the
colimit, hence zero at a later stage.

## Main results

* `CommRingCat.isColimitLocallyConstantSpecMapCoconeOfExists`: the image of a cocone of a
  filtered diagram of rings is a colimit if every element of the tip comes from a stage and every
  element of a stage vanishing in the tip vanishes at a later stage.
* `CommRingCat.isColimitLocallyConstantSpecMapCocone`: `locallyConstantSpec Λ` sends filtered
  colimit cocones of rings to colimit cocones.
* `TauCeti.absolutelyIntegrallyClosedSubrings.isColimitLocallyConstantSpecMapCocone`: for a
  directed union `S` of absolutely integrally closed subrings `B i` of a field over `D` and an
  ideal `J` of `D`, the locally constant functions on the spectrum of `S / J S` are the colimit of
  those on the spectra of the `B i / J (B i)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), via https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`: file `src/Lib/Cohomology/Etale/FilteredLimits.lean` (`isFilteredColimit_locConstSpec`)
and file `src/Lib/Cohomology/Etale/Basic.lean` (`locallyConstant_mem_of_indicator`). Here the
result is stated as `IsColimit` for `CommRingCat.locallyConstantSpec`, reflected from the
underlying types. The case of subrings, part (b) of `exists_cocone_iSup` in
`src/Lib/Cohomology/ProperBaseChange/Theorem.lean` there, is read off
`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`.
-/

public section

open CategoryTheory Limits

universe w u

namespace CommRingCat

variable {Λ : Type w} [AddCommGroup Λ]

/-- An additive subgroup of the locally constant functions `Spec A → Λ` that contains the
indicator of every clopen with every constant value is everything. -/
private theorem LocallyConstant.mem_of_indicator {A : Type u} [CommRing A]
    {S : AddSubgroup (LocallyConstant (PrimeSpectrum A) Λ)}
    (h : ∀ (a : Λ) (e : A) (he : IsIdempotentElem e),
      LocallyConstant.indicator (LocallyConstant.const (PrimeSpectrum A) a)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) ∈ S)
    (y : LocallyConstant (PrimeSpectrum A) Λ) : y ∈ S := by
  classical
  rw [y.eq_sum_indicator_fiberClopens_of_finite_range y.range_finite]
  refine sum_mem fun a _ ↦ ?_
  obtain ⟨e, he, h_e⟩ := PrimeSpectrum.isClopen_iff.mp (y.fiberClopens a).isClopen
  convert h a e he using 1
  ext x
  change Set.indicator (y.fiberClopens a : Set (PrimeSpectrum A)) (fun _ ↦ a) x =
    Set.indicator (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) (fun _ ↦ a) x
  rw [h_e]

/-- If every element of a stage of a filtered diagram of rings that vanishes in the tip of a
cocone vanishes at a later stage, then so does every locally constant function on its spectrum. -/
private theorem exists_map_locallyConstantSpec_eq_zero {J : Type u} [SmallCategory J]
    {L : J ⥤ CommRingCat.{u}} {c : Cocone L}
    (h_zero : ∀ (j : J) (x : L.obj j), c.ι.app j x = 0 → ∃ (i : J) (f : j ⟶ i), L.map f x = 0)
    {j : J} (x : LocallyConstant (PrimeSpectrum (L.obj j)) Λ)
    (hx : (locallyConstantSpec Λ).map (c.ι.app j) x = 0) :
    ∃ (i : J) (f : j ⟶ i), (locallyConstantSpec Λ).map (L.map f) x = 0 := by
  obtain ⟨e, he, h_locus⟩ : ∃ e : L.obj j, IsIdempotentElem e ∧
      {p | x p = 0} = PrimeSpectrum.zeroLocus {e} :=
    PrimeSpectrum.isClopen_iff_zeroLocus.mp
      ((LocallyConstant.isLocallyConstant x).isClopen_fiber 0)
  have h_nil : IsNilpotent (c.ι.app j e) := by
    refine nilpotent_iff_mem_prime.mpr fun P hP ↦ ?_
    have h_val : x (PrimeSpectrum.comap (c.ι.app j).hom ⟨P, hP⟩) = 0 :=
      congrArg (fun g : LocallyConstant (PrimeSpectrum c.pt) Λ ↦ g ⟨P, hP⟩) hx
    have := h_locus.le h_val
    simpa [PrimeSpectrum.mem_zeroLocus] using this
  obtain ⟨i, f, hf⟩ := h_zero j e ((he.map _).eq_zero_of_isNilpotent h_nil)
  refine ⟨i, f, LocallyConstant.ext fun p ↦ ?_⟩
  have : PrimeSpectrum.comap (L.map f).hom p ∈ PrimeSpectrum.zeroLocus {e} := by
    simp [PrimeSpectrum.mem_zeroLocus, hf]
  exact h_locus.ge this

/-- If every element of the tip of a cocone of a filtered diagram of rings comes from a stage and
every element of a stage that vanishes in the tip vanishes at a later stage, then every locally
constant function on the spectrum of the tip comes from a stage. -/
private theorem exists_map_locallyConstantSpec_eq {J : Type u} [SmallCategory J]
    [IsFiltered J] {L : J ⥤ CommRingCat.{u}} {c : Cocone L}
    (h_surj : ∀ y : c.pt, ∃ (j : J) (x : L.obj j), c.ι.app j x = y)
    (h_zero : ∀ (j : J) (x : L.obj j), c.ι.app j x = 0 → ∃ (i : J) (f : j ⟶ i), L.map f x = 0)
    (y : LocallyConstant (PrimeSpectrum c.pt) Λ) :
    ∃ (j : J) (x : LocallyConstant (PrimeSpectrum (L.obj j)) Λ),
      (locallyConstantSpec Λ).map (c.ι.app j) x = y := by
  -- the images of all stages form a subgroup
  let S : AddSubgroup (LocallyConstant (PrimeSpectrum c.pt) Λ) :=
    { carrier := {y | ∃ (j : J) (x : LocallyConstant (PrimeSpectrum (L.obj j)) Λ),
        (locallyConstantSpec Λ).map (c.ι.app j) x = y}
      zero_mem' := ⟨IsFiltered.nonempty.some, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨j, x, rfl⟩ ⟨j', x', rfl⟩
        refine ⟨IsFiltered.max j j',
          (locallyConstantSpec Λ).map (L.map (IsFiltered.leftToMax j j')) x +
          (locallyConstantSpec Λ).map (L.map (IsFiltered.rightToMax j j')) x', ?_⟩
        rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, ← Functor.map_comp, c.w, c.w]
      neg_mem' := by
        rintro _ ⟨j, x, rfl⟩
        exact ⟨j, -x, map_neg _ _⟩ }
  have h_mem (y : LocallyConstant (PrimeSpectrum c.pt) Λ) : y ∈ S := by
    refine LocallyConstant.mem_of_indicator (fun a e he ↦ ?_) y
    obtain ⟨j, x, rfl⟩ := h_surj e
    obtain ⟨i, f, hf⟩ := h_zero j (x * x - x) (by rw [map_sub, map_mul]; exact sub_eq_zero.mpr he)
    have hx : IsIdempotentElem (L.map f x) := by
      rw [map_sub, map_mul] at hf; exact sub_eq_zero.mp hf
    refine ⟨i, LocallyConstant.indicator (LocallyConstant.const _ a)
      (PrimeSpectrum.isClopen_iff.mpr ⟨_, hx, rfl⟩), LocallyConstant.ext fun p ↦ ?_⟩
    have h_e : c.ι.app j x = c.ι.app i (L.map f x) := by
      rw [← ConcreteCategory.comp_apply, c.w]
    have h_iff : PrimeSpectrum.comap (c.ι.app i).hom p ∈ PrimeSpectrum.basicOpen (L.map f x) ↔
        p ∈ PrimeSpectrum.basicOpen (c.ι.app j x) := by
      rw [h_e]; rfl
    change Set.indicator (SetLike.coe (PrimeSpectrum.basicOpen (L.map f x)))
        (fun _ ↦ a) (PrimeSpectrum.comap (c.ι.app i).hom p) =
      Set.indicator (SetLike.coe (PrimeSpectrum.basicOpen (R := c.pt) (c.ι.app j x)))
        (fun _ ↦ a) p
    by_cases hp : p ∈ PrimeSpectrum.basicOpen (c.ι.app j x)
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (h_iff.mpr hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt h_iff.mp hp)]
  exact h_mem y

/-- Locally constant functions `Spec A → Λ` turn a cocone of a filtered diagram of rings into a
colimit if every element of its tip comes from a stage and every element of a stage that vanishes
in the tip vanishes at a later stage. -/
noncomputable def isColimitLocallyConstantSpecMapCoconeOfExists {J : Type u} [SmallCategory J]
    [IsFiltered J] {L : J ⥤ CommRingCat.{u}} {c : Cocone L}
    (h_surj : ∀ y : c.pt, ∃ (j : J) (x : L.obj j), c.ι.app j x = y)
    (h_zero : ∀ (j : J) (x : L.obj j), c.ι.app j x = 0 → ∃ (i : J) (f : j ⟶ i), L.map f x = 0) :
    IsColimit ((locallyConstantSpec Λ).mapCocone c) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink.{u, w, u, w} _
  have : ReflectsColimit (L ⋙ locallyConstantSpec Λ) (forget AddCommGrpCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget AddCommGrpCat)
    (Types.FilteredColimit.isColimitOf' _ _ (fun y ↦ ?_)
      (fun j (x x' : LocallyConstant (PrimeSpectrum (L.obj j)) Λ) h ↦ ?_))
  · obtain ⟨j, x, hx⟩ := exists_map_locallyConstantSpec_eq h_surj h_zero y
    exact ⟨j, x, hx.symm⟩
  · obtain ⟨i, f, hf⟩ := exists_map_locallyConstantSpec_eq_zero h_zero (x - x') (by
      change (locallyConstantSpec Λ).map (c.ι.app j) x =
        (locallyConstantSpec Λ).map (c.ι.app j) x' at h
      rw [map_sub, h, sub_self])
    refine ⟨i, f, ?_⟩
    change (locallyConstantSpec Λ).map (L.map f) x = (locallyConstantSpec Λ).map (L.map f) x'
    rwa [map_sub, sub_eq_zero] at hf

/-- Locally constant functions `Spec A → Λ` commute with filtered colimits of rings. -/
noncomputable def isColimitLocallyConstantSpecMapCocone {J : Type u} [SmallCategory J]
    [IsFiltered J] {L : J ⥤ CommRingCat.{u}} {c : Cocone L} (hc : IsColimit c) :
    IsColimit ((locallyConstantSpec Λ).mapCocone c) :=
  isColimitLocallyConstantSpecMapCoconeOfExists (Concrete.isColimit_exists_rep L hc)
    fun j x hx ↦ by
      obtain ⟨i, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq L hc x (0 : L.obj j)
        (by rw [hx, map_zero])
      exact ⟨i, f, by rw [h, map_zero]⟩

end CommRingCat

namespace TauCeti.absolutelyIntegrallyClosedSubrings

variable {D : Type*} [CommRing D] {K : Type u} [Field K] {γ : D →+* K}

/-- For an ideal `J` of `D` and a monotone family `B` of absolutely integrally closed subrings of
`K` over a nonempty directed preorder, the locally constant functions on the spectrum of
`(⨆ i, B i) / J (⨆ i, B i)` are the colimit of those on the spectra of the rings `B i / J (B i)`:
`locallyConstantFunctor J γ Λ`, the functor that is Mayer–Vietoris exact on splittings, sends the
directed-union cocone to a colimit. -/
noncomputable def isColimitLocallyConstantSpecMapCocone (Λ : Type w) [AddCommGroup Λ]
    (J : Ideal D) {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((locallyConstantFunctor J γ Λ).mapCocone (iSupCocone B)) :=
  CommRingCat.isColimitLocallyConstantSpecMapCocone (isColimitMapCoconeQuotientFunctor J B)

end TauCeti.absolutelyIntegrallyClosedSubrings

