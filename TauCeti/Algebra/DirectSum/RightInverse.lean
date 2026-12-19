/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Order.SupIndep
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Projective
-- Provides `Module.Free.of_divisionRing`, which gives `Module.Projective k (Ni i)` over a field.
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Right inverses of surjective maps between internal sums

Let `p : M →ₗ[k] N` be a surjective linear map over a division ring `k`. Let the subspaces
`Mᵢ` span `M`, and let the subspaces `Nᵢ` be independent. If `p` maps each `Mᵢ` into `Nᵢ`,
then `p` has a right inverse `s` that maps each `Nᵢ` into `Mᵢ`.

## Main results

* `TauCeti.exists_rightInverse_mapsTo_of_surjective`: the right inverse `s` with `s(Nᵢ) ⊆ Mᵢ`.
-/

public section

open scoped DirectSum

namespace TauCeti

variable {k : Type*} [DivisionRing k] {ι : Type*} {M N : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Let `p : M →ₗ[k] N` be surjective. Let the subspaces `Mi i` span `M`, let the subspaces
`Ni i` be independent, and let `p` map each `Mi i` into `Ni i`. Then `p` has a right inverse `s`
that maps each `Ni i` into `Mi i`. -/
theorem exists_rightInverse_mapsTo_of_surjective (Mi : ι → Submodule k M)
    (Ni : ι → Submodule k N) (hMi : ⨆ i, Mi i = ⊤) (hNi : iSupIndep Ni)
    (p : M →ₗ[k] N) (hp : Function.Surjective p) (hmap : ∀ i, ∀ x ∈ Mi i, p x ∈ Ni i) :
    ∃ s : N →ₗ[k] M, (∀ i, ∀ y ∈ Ni i, s y ∈ Mi i) ∧
      p ∘ₗ s = LinearMap.id := by
  classical
  have hmapj : ∀ j, (Mi j).map p ≤ Ni j := fun j =>
    Submodule.map_le_iff_le_comap.2 fun x hx => hmap j x hx
  have hNspan : ⨆ j, Ni j = ⊤ := by
    have h1 : Submodule.map p (⨆ j, Mi j) ≤ ⨆ j, Ni j := by
      simp only [Submodule.map_iSup]; exact iSup_mono fun j => hmapj j
    rw [hMi, Submodule.map_top, LinearMap.range_eq_top.2 hp] at h1; exact top_le_iff.1 h1
  have hcomp : ∀ i, ∀ y ∈ Ni i, ∃ x ∈ Mi i, p x = y := by
    intro i y hy
    obtain ⟨x0, hx0⟩ := hp y
    have hx1 : x0 ∈ ⨆ j, Mi j := by rw [hMi]; exact Submodule.mem_top
    rw [iSup_split_single Mi i, Submodule.mem_sup] at hx1
    obtain ⟨a, ha, b, hb, hab⟩ := hx1
    rw [← hab, map_add] at hx0
    have h2 : Submodule.map p (⨆ j, ⨆ (_ : j ≠ i), Mi j) ≤
        ⨆ j, ⨆ (_ : j ≠ i), Ni j := by
      simp only [Submodule.map_iSup]; exact iSup_mono fun j => iSup_mono fun _ => hmapj j
    -- `iSupIndep` unfolds to exactly this disjointness, so no set membership is needed.
    have hdis : Disjoint (Ni i) (⨆ j, ⨆ (_ : j ≠ i), Ni j) := hNi i
    have h3 : p b = y - p a := by rw [← hx0, add_sub_cancel_left]
    have hpbN : p b ∈ Ni i := by rw [h3]; exact (Ni i).sub_mem hy (hmap i a ha)
    have hpb0 := Submodule.disjoint_def.1 hdis (p b) hpbN (h2 (Submodule.mem_map_of_mem hb))
    exact ⟨a, ha, by rw [hpb0, add_zero] at hx0; exact hx0⟩
  have hsurj : ∀ i, Function.Surjective (LinearMap.restrict p (hmap i)) := fun i z => by
    obtain ⟨x, hx, hpx⟩ := hcomp i z z.property; exact ⟨⟨x, hx⟩, Subtype.ext hpx⟩
  choose t ht using fun i => LinearMap.exists_rightInverse_of_surjective
    (LinearMap.restrict p (hmap i)) (LinearMap.range_eq_top.2 (hsurj i))
  obtain ⟨e, he⟩ :
      ∃ e : (⨁ i, Ni i) ≃ₗ[k] N, ∀ x, e x = DirectSum.coeLinearMap Ni x :=
    ⟨LinearEquiv.ofBijective (DirectSum.coeLinearMap Ni)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Ni).2
        ⟨hNi, hNspan⟩), fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (⨁ i, Ni i) →ₗ[k] M,
      ∀ (i : ι) (z : Ni i),
        S (DirectSum.of (fun j => ↥(Ni j)) i z) = (Mi i).subtype (t i z) :=
    ⟨DirectSum.toModule k ι M fun i => (Mi i).subtype ∘ₗ t i, fun i z => by
      simp only [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]⟩
  have hfg : p ∘ₗ S = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_toLinearMap, he,
      DirectSum.coeLinearMap_of, hS, Submodule.subtype_apply]
    -- The last step holds by unfolding the restriction and the coercion of the subtype.
    exact congrArg Subtype.val (LinearMap.congr_fun (ht i) z)
  refine ⟨S ∘ₗ e.symm.toLinearMap, fun i y hy => ?_, LinearMap.ext fun y => ?_⟩
  · have hyi : e.symm y = DirectSum.of (fun j => ↥(Ni j)) i ⟨y, hy⟩ := by
      rw [LinearEquiv.symm_apply_eq, he, DirectSum.coeLinearMap_of]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hyi, hS]
    exact (t i ⟨y, hy⟩).property
  · exact (LinearMap.congr_fun hfg (e.symm y)).trans (e.apply_symm_apply y)

end TauCeti

end
