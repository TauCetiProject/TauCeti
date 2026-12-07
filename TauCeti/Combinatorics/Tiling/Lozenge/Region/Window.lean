/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.UniformSampling
import Mathlib.MeasureTheory.Measure.Real

/-!
# The cylinder identities of the uniform measure on the tilings of a region

Let `ω`, `ω'` be plane tilings agreeing off a finite set `F` of edges, let `E` be a finite window
containing every edge of every face that contains an edge of `F`, and let `v` be a translation such
that every face containing an edge of `F` lies, translated by `v`, in the region `R`. Then every
tiling `ζ` of `R` agreeing with `ω` on the translated window `v +ᵥ E` can be *reglued*: replacing it
on `v +ᵥ F` by the translated pattern of `ω'` gives a tiling of `R` agreeing with `ω'` on `v +ᵥ E`.
A face of `R` meeting `v +ᵥ F` is the translate of a face round `F`, whose edges lie in `E`, so
the reglued configuration carries there the pattern of the plane tiling `ω'`; every other face of
`R` sees only `ζ`. An edge of `v +ᵥ F` used by `ω'` has both faces in `R` by the assumption on `v`.
Regluing back with `ω` undoes it, so regluing is a bijection between the tilings of `R` agreeing
with `ω` on `v +ᵥ E` and those agreeing with `ω'` there
(`TauCeti.ncard_setOf_isTiling_inter_cylinder_eq`).

So the uniform measure on the tilings of `R` gives the translated cylinders of `ω` and `ω'` on `E`
equal mass (`TauCeti.uniformOn_setOf_isTiling_cylinder_eq`): these are the cylinder identities of
lozenge Gibbs measures, seen from the vertex `v`, for the windows whose faces lie in `R − v`. The
uniform measure on the tilings of `R` is carried by them
(`TauCeti.uniformOn_setOf_isTiling_setOf_not_isTiling`).

## Main statements

* `TauCeti.subset_of_forall_mem_edges_imp_mem`: a window containing every edge of every face meeting
  `F` contains `F`; it is shared with the torus windows of
  `TauCeti.Combinatorics.Tiling.Lozenge.Torus.Window`.
* `TauCeti.ncard_setOf_isTiling_inter_cylinder_eq`: the tilings of `R` agreeing with `ω` on
  `v +ᵥ E` are as many as those agreeing with `ω'` on `v +ᵥ E`.
* `TauCeti.uniformOn_setOf_isTiling_cylinder_eq`: the cylinder identity for the uniform measure on
  the tilings of `R`.
* `TauCeti.uniformOn_setOf_isTiling_setOf_not_isTiling`: the uniform measure on the tilings of `R`
  is carried by them.

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Section 13.2.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {R : Set TriFace} {F E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool} {v : ℤ × ℤ}

open Classical in
/-- The regluing of `ζ` along `v +ᵥ F` with the translated pattern of `ω`: at an edge `e` with
`-v +ᵥ e ∈ F` it is `ω (-v +ᵥ e)`, and elsewhere it is `ζ e`. -/
private noncomputable def reglue (v : ℤ × ℤ) (F : Finset TriEdge) (ω ζ : TriEdge → Bool) :
    TriEdge → Bool :=
  fun e => if -v +ᵥ e ∈ F then ω (-v +ᵥ e) else ζ e

private theorem reglue_of_mem {e : TriEdge} (he : -v +ᵥ e ∈ F) :
    reglue v F ω ζ e = ω (-v +ᵥ e) := by
  simp [reglue, he]

private theorem reglue_of_notMem {e : TriEdge} (he : -v +ᵥ e ∉ F) :
    reglue v F ω ζ e = ζ e := by
  simp [reglue, he]

/-- Regluing twice along `F` is regluing once, with the second pattern. -/
private theorem reglue_reglue (v : ℤ × ℤ) (F : Finset TriEdge) (ω ω' ζ : TriEdge → Bool) :
    reglue v F ω (reglue v F ω' ζ) = reglue v F ω ζ := by
  funext e
  by_cases he : -v +ᵥ e ∈ F
  · rw [reglue_of_mem he, reglue_of_mem he]
  · rw [reglue_of_notMem he, reglue_of_notMem he, reglue_of_notMem he]

/-- Regluing with the pattern that `ζ` already has on `v +ᵥ F` does not change `ζ`. -/
private theorem reglue_eq_self (hζ : ∀ e ∈ F, ζ (v +ᵥ e) = ω e) : reglue v F ω ζ = ζ := by
  funext e
  by_cases he : -v +ᵥ e ∈ F
  · rw [reglue_of_mem he, ← hζ _ he, vadd_neg_vadd]
  · exact reglue_of_notMem he

/-- A window containing every edge of every face meeting `F` contains `F`. -/
theorem subset_of_forall_mem_edges_imp_mem
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    F ⊆ E := fun f hf =>
  hE f hf f.whiteFace f f.mem_whiteFace_edges f.mem_whiteFace_edges

/-- **The reglued configuration carries the pattern of `ω'` on `v +ᵥ E`.** -/
private theorem reglue_vadd_eq (hζE : ∀ e ∈ E, ζ (v +ᵥ e) = ω e) (hF : ∀ e ∉ F, ω e = ω' e)
    {e : TriEdge} (he : e ∈ E) : reglue v F ω' ζ (v +ᵥ e) = ω' e := by
  by_cases heF : e ∈ F
  · rw [reglue_of_mem (by rwa [neg_vadd_vadd]), neg_vadd_vadd]
  · rw [reglue_of_notMem (by rwa [neg_vadd_vadd]), hζE e he, hF e heF]

/-- **The reglued configuration is a tiling of `R`.** A face of `R` meeting `v +ᵥ F` is the
translate of a face round `F`, whose edges lie in `E`, where the reglued configuration has the
translated pattern of the plane tiling `ω'`; every other face of `R` sees only `ζ`. -/
private theorem isTiling_reglue (hζ : IsTiling R {e | ζ e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hζE : ∀ e ∈ E, ζ (v +ᵥ e) = ω e)
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    (hR : ∀ e ∈ F, ∀ f : TriFace, e ∈ f.edges → v +ᵥ f ∈ R) :
    IsTiling R {e | reglue v F ω' ζ e = true} := by
  refine isTiling_def.2 ⟨fun e he f hef => ?_, fun f hf => ?_⟩
  · by_cases heF : -v +ᵥ e ∈ F
    · simpa using hR _ heF (-v +ᵥ f) (TriEdge.vadd_mem_edges_vadd.2 hef)
    · rw [mem_ofPred_eq, reglue_of_notMem heF] at he
      exact hζ.mem_of_mem_edges he hef
  rw [TriFace.existsUnique_mem_edges_iff]
  by_cases hfF : ∃ k₀, -v +ᵥ f.edge k₀ ∈ F
  · obtain ⟨k₀, hk₀⟩ := hfF
    -- The face `-v +ᵥ f` contains an edge of `F`, so all its edges lie in `E`.
    have hE' : ∀ k, -v +ᵥ f.edge k ∈ E := fun k => by
      refine hE _ hk₀ (-v +ᵥ f) _ ?_ ?_ <;> rw [← TriFace.edge_vadd] <;>
        exact TriFace.edge_mem_edges _ _
    have hval : ∀ k, reglue v F ω' ζ (f.edge k) = ω' ((-v +ᵥ f).edge k) := fun k => by
      rw [TriFace.edge_vadd, ← reglue_vadd_eq hζE hF (hE' k),
        vadd_neg_vadd]
    simp_rw [mem_ofPred_eq, hval]
    exact isTiling_univ_setOf_iff.1 hω' _
  · push Not at hfF
    simp_rw [mem_ofPred_eq, reglue_of_notMem (hfF _)]
    simpa using (TriFace.existsUnique_mem_edges_iff f _).1 (hζ.existsUnique hf)

/-- Regluing maps the tilings of `R` agreeing with `ω` on `v +ᵥ E` into those agreeing with `ω'` on
`v +ᵥ E`. -/
private theorem reglue_mem (hω' : IsTiling univ {e | ω' e = true}) (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    (hR : ∀ e ∈ F, ∀ f : TriFace, e ∈ f.edges → v +ᵥ f ∈ R)
    (hζ : ζ ∈ {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
      {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e}) :
    reglue v F ω' ζ ∈ {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
      {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e} :=
  ⟨isTiling_reglue hζ.1 hω' hζ.2 hF hE hR,
    fun _ he => reglue_vadd_eq hζ.2 hF he⟩

/-- **Regluing is a bijection**: if the plane tilings `ω`, `ω'` agree off `F`, the window `E`
contains every edge of every face containing an edge of `F`, and every such face lies in `R` once
translated by `v`, then the tilings of `R` agreeing with `ω` on `v +ᵥ E` are as many as those
agreeing with `ω'` on `v +ᵥ E`. -/
theorem ncard_setOf_isTiling_inter_cylinder_eq (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    (hR : ∀ e ∈ F, ∀ f : TriFace, e ∈ f.edges → v +ᵥ f ∈ R) :
    ({ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e}).ncard =
      ({ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e}).ncard := by
  have hF' : ∀ e ∉ F, ω' e = ω e := fun e he => (hF e he).symm
  have hsub := subset_of_forall_mem_edges_imp_mem hE
  refine ncard_congr (fun ζ _ => reglue v F ω' ζ) (fun ζ hζ => reglue_mem hω' hF hE hR hζ)
    (fun ζ ζ' hζ hζ' hζζ' => ?_)
    (fun ζ hζ => ⟨reglue v F ω ζ, reglue_mem hω hF' hE hR hζ, ?_⟩)
  · -- Regluing back with `ω` recovers the tiling.
    rw [← reglue_eq_self fun f hf => hζ.2 f (hsub hf),
      ← reglue_eq_self fun f hf => hζ'.2 f (hsub hf), ← reglue_reglue v F ω ω' ζ, hζζ',
      reglue_reglue]
  · rw [reglue_reglue, reglue_eq_self fun f hf => hζ.2 f (hsub hf)]

/-- **The cylinder identities of the uniform measure on the tilings of a region.** If the plane
tilings `ω`, `ω'` agree off `F`, the window `E` contains every edge of every face containing an
edge of `F`, and every such face lies in `R` once translated by `v`, then the uniform measure on
the tilings of `R` gives the cylinders of `ω` and `ω'` on `v +ᵥ E` equal mass. -/
theorem uniformOn_setOf_isTiling_cylinder_eq (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    (hR : ∀ e ∈ F, ∀ f : TriFace, e ∈ f.edges → v +ᵥ f ∈ R) :
    uniformOn {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}}
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e} =
      uniformOn {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}}
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e} := by
  rw [← measureReal_eq_measureReal_iff, measureReal_def, measureReal_def,
    Probability.uniformOn_toReal, Probability.uniformOn_toReal]
  simp only [Nat.card_coe_set_eq, ncard_setOf_isTiling_inter_cylinder_eq hω hω' hF hE hR]

/-- The uniform measure on the tilings of a region is carried by its tilings. -/
theorem uniformOn_setOf_isTiling_setOf_not_isTiling (R : Set TriFace) :
    uniformOn {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}}
      {ζ | ¬IsTiling R {e | ζ e = true}} = 0 := by
  rw [← measureReal_eq_zero_iff, measureReal_def, Probability.uniformOn_toReal]
  simp

end TauCeti
