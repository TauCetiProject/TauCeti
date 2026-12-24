/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstExit
import TauCeti.Logic.Equiv.Set

/-!
# Sieve equivalence

Let `f : X ≃ X'` and `g : Y ≃ Y'` be bijections, where `Y ⊆ X` and `Y' ⊆ X'`. For finite sets the
complements `X \ Y` and `X' \ Y'` then have the same number of elements, and sieve equivalence
constructs an explicit bijection between them out of `f` and `g`: send `x ∈ X \ Y` to `f x`, and as
long as the result lies in `Y'`, apply `f ∘ g⁻¹` to it. It is enough that `Y` is finite. Without
that the construction can fail: for `X = X' = Y = ℕ`, `Y' = ℕ \ {0}`, `f` the identity and `g` the
successor map, `X \ Y` is empty and `X' \ Y'` is not.

The same iteration, for an equivalence `A ⊕ U ≃ B ⊕ U` in place of `f` and `g`, is the trace
`Equiv.trace`.

## Main definitions

* `Equiv.sieveReturn f g`: the map on `X'` that is `f ∘ g⁻¹` on `Y'` and the identity elsewhere.
* `Equiv.sieveEquiv f g`: the bijection `X \ Y ≃ X' \ Y'` of sieve equivalence.

## Main results

* `Equiv.exists_iterate_sieveReturn_notMem`: if `Y` is finite, the iteration started at `f x` with
  `x ∉ Y` leaves `Y'`.
* `Equiv.bijOn_firstExit_sieveReturn`: sieve equivalence.
* `Equiv.sieveEquiv_symm`: the inverse of the bijection given by `f` and `g` is the bijection given
  by `f⁻¹` and `g⁻¹`.
* `Equiv.firstExit_sieveReturn_of_disjoint`, `Equiv.coe_sieveEquiv_refl_of_disjoint`: if the image
  of `Y` under `f` is disjoint from `Y'`, a single step suffices; in particular, for disjoint
  subsets `Y` and `Y'` of `X` and `f` the identity, the bijection is `g⁻¹` on `Y'` and the identity
  elsewhere.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.6, equations (2.33) and (2.34).
* B. Gordon, *Sieve-equivalence and explicit bijections*, J. Combin. Theory Ser. A 34 (1983), 90–93.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `EnumerativeCombinatorics.sieveStep` and
  `EnumerativeCombinatorics.sieveEquivalenceMap` in `EnumerativeCombinatorics/Definitions.lean`, and
  `EnumerativeCombinatorics.exists_iterate_sieveStep_notMem`,
  `EnumerativeCombinatorics.sieveEquivalenceMap_symm_leftInvOn` and
  `EnumerativeCombinatorics.bijOn_sieveEquivalenceMap` in
  `EnumerativeCombinatorics/InclusionExclusion/InvolutionPrinciple.lean`. The iteration there runs
  on `X`, and here on `X'`.
-/

public section

open Function Set

namespace Equiv

variable {X X' : Type*} {Y : Set X} {Y' : Set X'} (f : X ≃ X') (g : Y ≃ Y')

open scoped Classical in
/-- The return map of sieve equivalence: `y ↦ f (g⁻¹ y)` for `y ∈ Y'`, and the identity outside
`Y'`. -/
noncomputable def sieveReturn (y : X') : X' := if h : y ∈ Y' then f (g.symm ⟨y, h⟩) else y

variable {y : X'}

theorem sieveReturn_of_mem (h : y ∈ Y') : f.sieveReturn g y = f (g.symm ⟨y, h⟩) :=
  dite_eq_left h

@[simp] theorem sieveReturn_of_notMem (h : y ∉ Y') : f.sieveReturn g y = y := dite_eq_right h

@[simp] theorem sieveReturn_coe (y : Y') : f.sieveReturn g y = f (g.symm y) :=
  f.sieveReturn_of_mem g y.property

/-- The return map sends `Y'` bijectively onto the image of `Y` under `f`. -/
theorem bijOn_sieveReturn : BijOn (f.sieveReturn g) Y' (f '' Y) :=
  bijOn_of_coe_eq (g.symm.trans (f.image Y)) fun y ↦ by simp

/-- The hypotheses under which the general results on first exits apply to the return map, with
first exits from `f '' Yᶜ` into `Y'ᶜ`. -/
private theorem bijOn_sieveReturn_univ_sdiff [Finite Y] :
    BijOn (f.sieveReturn g) (univ \ Y'ᶜ) (univ \ (f '' Yᶜ)) ∧ (univ \ Y'ᶜ).Finite := by
  simp only [f.image_compl, sdiff_compl, univ_inter]
  exact ⟨f.bijOn_sieveReturn g, finite_coe_iff.1 (.of_equiv Y g)⟩

/-- If `Y` is finite, then for `x ∉ Y` some iterate of the return map at `f x` lies outside
`Y'`. -/
theorem exists_iterate_sieveReturn_notMem [Finite Y] {x : X} (hx : x ∉ Y) :
    ∃ n, (f.sieveReturn g)^[n] (f x) ∉ Y' :=
  have ⟨h, hfin⟩ := f.bijOn_sieveReturn_univ_sdiff g
  h.mapsTo.exists_iterate_mem h.injOn (subset_univ _) hfin (mem_image_of_mem f hx)

/-- **Sieve equivalence** (Stanley, (2.33)): if `Y` is finite, sending `x` to the first point
outside `Y'` of the orbit of `f x` under the return map is a bijection from the complement of `Y`
onto the complement of `Y'`. -/
theorem bijOn_firstExit_sieveReturn [Finite Y] :
    BijOn (fun x ↦ firstExit (f.sieveReturn g) (· ∉ Y') (f x)) Yᶜ Y'ᶜ :=
  have ⟨h, hfin⟩ := f.bijOn_sieveReturn_univ_sdiff g
  (h.firstExit (subset_univ _) (subset_univ _) hfin).comp f.injective.injOn.bijOn_image

/-- The bijection of **sieve equivalence** from the complement of a finite set `Y` onto the
complement of `Y'`, given by bijections `f : X ≃ X'` and `g : Y ≃ Y'`. It sends `x` to the first
point outside `Y'` of the orbit of `f x` under `Equiv.sieveReturn f g`. -/
noncomputable def sieveEquiv [Finite Y] : ↥(Yᶜ) ≃ ↥(Y'ᶜ) :=
  BijOn.equiv _ (f.bijOn_firstExit_sieveReturn g)

@[simp] theorem coe_sieveEquiv_apply [Finite Y] (x : ↥(Yᶜ)) :
    (f.sieveEquiv g x : X') = firstExit (f.sieveReturn g) (· ∉ Y') (f x) := by
  rw [sieveEquiv, BijOn.equiv_apply]

/-- The inverse of the bijection of sieve equivalence given by `f` and `g` is the one given by
`f.symm` and `g.symm`. -/
@[simp] theorem sieveEquiv_symm [Finite Y] [Finite Y'] :
    (f.sieveEquiv g).symm = f.symm.sieveEquiv g.symm := by
  refine Equiv.ext fun y ↦ (f.sieveEquiv g).symm_apply_eq.2 (Subtype.ext ?_)
  -- Transported to `X'`, the return map of `f.symm` and `g.symm` inverts that of `f` and `g`.
  have hψ : ∀ z ∈ univ \ (f '' Yᶜ), f.conj (f.symm.sieveReturn g.symm) z ∈ univ \ Y'ᶜ ∧
      f.sieveReturn g (f.conj (f.symm.sieveReturn g.symm) z) = z := by
    simp only [f.image_compl, sdiff_compl, univ_inter]
    rintro _ ⟨x, hx, rfl⟩
    simp [sieveReturn_of_mem _ _ hx]
  have hfin : (univ \ (f '' Yᶜ)).Finite := by
    simpa [f.image_compl, sdiff_compl] using Y.toFinite.image f
  have h := LeftInvOn.firstExit (fun z hz ↦ (hψ z hz).2) (fun z hz ↦ (hψ z hz).1) (subset_univ _)
    hfin y.property
  have hexit := (f.semiconj_conj (f.symm.sieveReturn g.symm)).firstExit (· ∈ f '' Yᶜ) (f.symm y)
  rw [f.apply_symm_apply] at hexit
  rw [hexit] at h
  simpa using h.symm

/-- If the image of `Y` under `f` is disjoint from `Y'`, the first exit from `Y'` is reached after
at most one step of the return map. -/
theorem firstExit_sieveReturn_of_disjoint (h : Disjoint (f '' Y) Y') (y : X') :
    firstExit (f.sieveReturn g) (· ∉ Y') y = f.sieveReturn g y := by
  by_cases hy : y ∈ Y'
  · have hexit : f.sieveReturn g y ∉ Y' :=
      h.notMem_of_mem_left ((f.bijOn_sieveReturn g).mapsTo hy)
    simpa only [iterate_one] using firstExit_eq_iterate (φ := f.sieveReturn g) (p := (· ∉ Y'))
      (a := y) (n := 1) (by rwa [iterate_one]) (by simpa using hy)
  · simp [hy]

/-- Stanley, (2.34): for disjoint subsets `Y` and `Y'` of one type and `f` the identity, the
bijection of sieve equivalence is `g⁻¹` on `Y'` and the identity elsewhere. -/
theorem coe_sieveEquiv_refl_of_disjoint {Y' : Set X} [DecidablePred (· ∈ Y')] [Finite Y]
    (h : Disjoint Y Y') (g : Y ≃ Y') (x : ↥(Yᶜ)) :
    ((Equiv.refl X).sieveEquiv g x : X) = if hx : (x : X) ∈ Y' then ↑(g.symm ⟨x, hx⟩) else ↑x := by
  rw [coe_sieveEquiv_apply, firstExit_sieveReturn_of_disjoint _ _ (by simpa using h)]
  split_ifs with hx
  · simp [sieveReturn_of_mem _ _ hx]
  · simp [hx]

end Equiv
