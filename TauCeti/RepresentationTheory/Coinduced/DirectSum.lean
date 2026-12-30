/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RepresentationTheory.Intertwining

/-!
# Compact-finite coinduction and direct sums

Coinduction does not commute with infinite direct sums: a covariant function on `G` with values
in `⨁ i, V i` may have nonzero components for infinitely many `i`. It does on the vectors that are
finite under a subgroup `K` with `G = P K`, because such a function is determined by its values
on `K`, and these span a finite-dimensional space. For a parabolic subgroup `P` with Iwasawa
decomposition `G = P K`, the compact-finite vectors induced from a sum of representations of `P`
are therefore sums of compact-finite vectors induced from the summands.

## Main statements

* `Representation.gFiniteSubmodule_coind_directSum`
-/

public section

open DirectSum

namespace Representation

variable {k P G K ι : Type*} [Field k] [Monoid P] [Monoid G] [Monoid K] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (φ : P →* G) (κ : K →* G)
  (ρ : ∀ i, Representation k P (V i))

/-- A `K`-finite covariant function on `G = P K` with values in a direct sum has nonzero
components for only finitely many indices. -/
private theorem exists_finset_forall_apply_eq_zero (hG : ∀ g, ∃ p x, φ p * κ x = g)
    {f : coindV φ (directSum ρ)}
    (hf : IsGFinite (MonoidHom.comp (coind φ (directSum ρ)) κ) f) :
    ∃ s : Finset ι, ∀ g, ∀ i ∉ s, f.val g i = 0 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ((isGFinite_iff _ _).1 hf)
  let s : Finset ι := S.biUnion fun u ↦ DFinsupp.support (u.val 1)
  have hs : ∀ u ∈ Submodule.span k (S : Set (coindV φ (directSum ρ))), ∀ i ∉ s,
      u.val 1 i = 0 := by
    intro u hu i hi
    induction hu using Submodule.span_induction with
    | mem u hu =>
      by_contra h
      exact hi (Finset.mem_biUnion.2 ⟨u, hu, DFinsupp.mem_support_iff.2 h⟩)
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [DirectSum.smul_apply, hu]
  refine ⟨s, fun g i hi ↦ ?_⟩
  obtain ⟨p, x, rfl⟩ := hG g
  have hx : f.val (κ x) i = 0 := by
    have h := hs (coind φ (directSum ρ) (κ x) f)
      (hS ▸ Submodule.subset_span (Set.mem_range_self x)) i hi
    rwa [coe_coind_apply, one_mul] at h
  rw [mem_coindV.1 f.property, directSum_apply, DirectSum.lmap_apply, hx, map_zero]

/-- **Compact-finite coinduction commutes with direct sums.** If every element of `G` is a
product of an element of `P` and one of `K`, then the `K`-finite vectors coinduced from
`⨁ i, V i` are the sums of `K`-finite vectors coinduced from the `V i`. -/
theorem gFiniteSubmodule_coind_directSum [DecidableEq ι] (hG : ∀ g, ∃ p x, φ p * κ x = g) :
    gFiniteSubmodule (MonoidHom.comp (coind φ (directSum ρ)) κ) =
      ⨆ i, (gFiniteSubmodule (MonoidHom.comp (coind φ (ρ i)) κ)).map
        (coindMap φ (IntertwiningMap.lof ρ i)).toLinearMap := by
  refine le_antisymm (fun f hf ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [mem_gFiniteSubmodule] at hf
    obtain ⟨s, hs⟩ := exists_finset_forall_apply_eq_zero φ κ ρ hG hf
    have hsum : f = ∑ i ∈ s, coindMap φ (IntertwiningMap.lof ρ i)
        (coindMap φ (IntertwiningMap.component ρ i) f) := by
      ext g j
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, DirectSum.sum_apply,
        coe_coindMap_apply_apply, IntertwiningMap.lof_apply, IntertwiningMap.component_apply]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single_of_mem j hj fun i _ hij ↦ ?_, DirectSum.lof_eq_of,
          DirectSum.of_eq_same]
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij.symm]
      · rw [Finset.sum_eq_zero fun i hi ↦ ?_]
        · exact hs g j hj
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact hj hi)]
    have hfin (i : ι) : IsGFinite (MonoidHom.comp (coind φ (ρ i)) κ)
        (coindMap φ (IntertwiningMap.component ρ i) f) := by
      simpa only [IntertwiningMap.coe_res] using
        hf.map ((coindMap φ (IntertwiningMap.component ρ i)).res κ)
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      (Submodule.mem_map_of_mem ((mem_gFiniteSubmodule _).2 (hfin i)))
  · rw [← IntertwiningMap.toLinearMap_res _ κ]
    exact map_gFiniteSubmodule_le _

end Representation
