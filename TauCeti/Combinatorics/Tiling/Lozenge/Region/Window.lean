/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# The cylinder identities of the uniform measure on the tilings of a region

Let `ω`, `ω'` be plane tilings agreeing off a finite window `E`, and let `v` be a translation. Every
tiling `ζ` of the region `R` agreeing with `ω` on the translated window `v +ᵥ E` can be *reglued*:
replacing it on `v +ᵥ E` by the translated pattern of `ω'` gives a tiling of `R` agreeing with `ω'`
on `v +ᵥ E`. On a face where `ω` and `ω'` differ, the edge used by `ω` differs from `ω'`, so it lies
in `E`; `ζ` uses its translate, so the translated face lies in `R`, and the reglued configuration
carries there the pattern of the plane tiling `ω'`. On every other face the reglued configuration
agrees with `ζ`. Regluing back with `ω` undoes it, so regluing is a bijection between the tilings
of `R` agreeing with `ω` on `v +ᵥ E` and those agreeing with `ω'` there
(`TauCeti.ncard_setOf_isTiling_inter_cylinder_eq`).

So the uniform measure on the tilings of `R` gives the translated cylinders of `ω` and `ω'` on `E`
equal mass (`TauCeti.uniformOn_setOf_isTiling_cylinder_eq`): these are the cylinder identities of
lozenge Gibbs measures, seen from the vertex `v`.

## Main statements

* `TauCeti.ncard_setOf_isTiling_inter_cylinder_eq`: the tilings of `R` agreeing with `ω` on
  `v +ᵥ E` are as many as those agreeing with `ω'` on `v +ᵥ E`.
* `TauCeti.uniformOn_setOf_isTiling_cylinder_eq`: the cylinder identity for the uniform measure on
  the tilings of `R`.

## Implementation notes

The reglued configuration is the `Finset.piecewise` of the translated pattern of `ω'` on `v +ᵥ E`
and of `ζ` elsewhere.

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Section 13.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace TauCeti

variable {R : Set TriFace} {E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool} {v : ℤ × ℤ}

/-- Regluing with the pattern that `ζ` already has on `v +ᵥ E` does not change `ζ`. -/
private theorem piecewise_vadd_eq_self (hζ : ∀ e ∈ E, ζ (v +ᵥ e) = ω e) :
    (v +ᵥ E).piecewise (fun e => ω (-v +ᵥ e)) ζ = ζ := by
  funext e
  by_cases he : e ∈ v +ᵥ E
  · rw [Finset.piecewise_eq_of_mem _ _ _ he, ← hζ _ (Finset.neg_vadd_mem_iff.2 he),
      vadd_neg_vadd]
  · exact Finset.piecewise_eq_of_notMem _ _ _ he

/-- **The reglued configuration on a face.** On a face `f` whose translate `-v +ᵥ f` carries the
same pattern under `ω` and `ω'`, the reglued configuration agrees with `ζ`. On any other face `f`,
the face lies in `R` and the reglued configuration carries the translated pattern of `ω'`. -/
private theorem piecewise_vadd_face (hζ : IsTiling R {e | ζ e = true})
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hζE : ∀ e ∈ E, ζ (v +ᵥ e) = ω e) (hE : ∀ e ∉ E, ω e = ω' e) (f : TriFace) :
    (∀ k, (v +ᵥ E).piecewise (fun e => ω' (-v +ᵥ e)) ζ (f.edge k) = ζ (f.edge k)) ∨
      (f ∈ R ∧ ∀ k, (v +ᵥ E).piecewise (fun e => ω' (-v +ᵥ e)) ζ (f.edge k) =
        ω' (-v +ᵥ f.edge k)) := by
  by_cases hd : ∀ k, ω (-v +ᵥ f.edge k) = ω' (-v +ᵥ f.edge k)
  · refine .inl fun k => ?_
    by_cases hk : f.edge k ∈ v +ᵥ E
    · rw [Finset.piecewise_eq_of_mem _ _ _ hk, ← hd k, ← hζE _ (Finset.neg_vadd_mem_iff.2 hk),
        vadd_neg_vadd]
    · exact Finset.piecewise_eq_of_notMem _ _ _ hk
  push Not at hd
  obtain ⟨j, hj⟩ := hd
  obtain ⟨a, ha, hau⟩ := isTiling_univ_setOf_iff.1 hω (-v +ᵥ f)
  simp only [TriFace.edge_vadd] at ha hau
  -- The edge of `-v +ᵥ f` used by `ω` is not used by `ω'`, so it lies in `E`.
  have haE : -v +ᵥ f.edge a ∈ E := by
    by_contra haE
    have ha' : ω' (-v +ᵥ f.edge a) = true := (hE _ haE) ▸ ha
    obtain ⟨b, -, hbu⟩ := isTiling_univ_setOf_iff.1 hω' (-v +ᵥ f)
    simp only [TriFace.edge_vadd] at hbu
    apply hj
    by_cases hja : j = a
    · rw [hja, ha, ha']
    · rw [Bool.eq_false_iff.2 fun h => hja (hau j h),
        Bool.eq_false_iff.2 fun h => hja ((hbu j h).trans (hbu a ha').symm)]
  -- So `ζ` uses its translate, an edge of `f`, and `f` lies in `R`.
  have hζa : ζ (f.edge a) = true := by
    rw [← vadd_neg_vadd v (f.edge a), hζE _ haE, ha]
  have hf : f ∈ R := hζ.mem_of_mem_edges hζa (f.edge_mem_edges a)
  refine .inr ⟨hf, fun k => ?_⟩
  by_cases hk : f.edge k ∈ v +ᵥ E
  · exact Finset.piecewise_eq_of_mem _ _ _ hk
  rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
  have hk' : -v +ᵥ f.edge k ∉ E := mt Finset.neg_vadd_mem_iff.1 hk
  have hka : k ≠ a := by
    rintro rfl
    exact hk' haE
  obtain ⟨c, -, hcu⟩ := (TriFace.existsUnique_mem_edges_iff f _).1 (hζ.existsUnique hf)
  rw [← hE _ hk', Bool.eq_false_iff.2 fun h => hka (hau k h)]
  exact Bool.eq_false_iff.2 fun h => hka ((hcu k h).trans (hcu a hζa).symm)

/-- **The reglued configuration is a tiling of `R`.** -/
private theorem isTiling_piecewise_vadd (hζ : IsTiling R {e | ζ e = true})
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hζE : ∀ e ∈ E, ζ (v +ᵥ e) = ω e) (hE : ∀ e ∉ E, ω e = ω' e) :
    IsTiling R {e | (v +ᵥ E).piecewise (fun e => ω' (-v +ᵥ e)) ζ e = true} := by
  refine isTiling_def.2 ⟨fun e he f hef => ?_, fun f hf => ?_⟩
  · rw [mem_ofPred_eq, ← TriFace.mem_edges_iff_edge_eq.1 hef] at he
    rcases piecewise_vadd_face hζ hω hω' hζE hE f with h | ⟨hf, -⟩
    · rw [h] at he
      exact hζ.mem_of_mem_edges he (f.edge_mem_edges _)
    · exact hf
  rw [TriFace.existsUnique_mem_edges_iff]
  rcases piecewise_vadd_face hζ hω hω' hζE hE f with h | ⟨-, h⟩
  · simp_rw [mem_ofPred_eq, h]
    simpa using (TriFace.existsUnique_mem_edges_iff f _).1 (hζ.existsUnique hf)
  · simp_rw [mem_ofPred_eq, h]
    simpa using isTiling_univ_setOf_iff.1 hω' (-v +ᵥ f)

/-- Regluing maps the tilings of `R` agreeing with `ω` on `v +ᵥ E` into those agreeing with `ω'` on
`v +ᵥ E`. -/
private theorem piecewise_vadd_mem (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hE : ∀ e ∉ E, ω e = ω' e)
    (hζ : ζ ∈ {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
      {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e}) :
    (v +ᵥ E).piecewise (fun e => ω' (-v +ᵥ e)) ζ ∈
      {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩ {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e} :=
  ⟨isTiling_piecewise_vadd hζ.1 hω hω' hζ.2 hE, fun e he => by
    rw [Finset.piecewise_eq_of_mem _ _ _ ((Finset.vadd_mem_vadd_finset_iff v).2 he),
      neg_vadd_vadd]⟩

/-- **Regluing is a bijection**: if the plane tilings `ω`, `ω'` agree off the window `E`, then the
tilings of `R` agreeing with `ω` on `v +ᵥ E` are as many as those agreeing with `ω'` on
`v +ᵥ E`. -/
theorem ncard_setOf_isTiling_inter_cylinder_eq (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hE : ∀ e ∉ E, ω e = ω' e) :
    ({ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e}).ncard =
      ({ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}} ∩
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e}).ncard := by
  have hE' : ∀ e ∉ E, ω' e = ω e := fun e he => (hE e he).symm
  refine ncard_congr (fun ζ _ => (v +ᵥ E).piecewise (fun e => ω' (-v +ᵥ e)) ζ)
    (fun ζ hζ => piecewise_vadd_mem hω hω' hE hζ) (fun ζ ζ' hζ hζ' hζζ' => ?_)
    (fun ζ hζ => ⟨(v +ᵥ E).piecewise (fun e => ω (-v +ᵥ e)) ζ,
      piecewise_vadd_mem hω' hω hE' hζ, ?_⟩)
  · -- Regluing back with `ω` recovers the tiling.
    rw [← piecewise_vadd_eq_self hζ.2, ← piecewise_vadd_eq_self hζ'.2,
      ← (v +ᵥ E).piecewise_idem_right (fun e => ω (-v +ᵥ e)) (fun e => ω' (-v +ᵥ e)) ζ, hζζ',
      Finset.piecewise_idem_right]
  · rw [Finset.piecewise_idem_right, piecewise_vadd_eq_self hζ.2]

/-- **The cylinder identities of the uniform measure on the tilings of a region.** If the plane
tilings `ω`, `ω'` agree off the window `E`, then the uniform measure on the tilings of `R` gives
the cylinders of `ω` and `ω'` on `v +ᵥ E` equal mass. -/
theorem uniformOn_setOf_isTiling_cylinder_eq (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hE : ∀ e ∉ E, ω e = ω' e) :
    uniformOn {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}}
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω e} =
      uniformOn {ζ : TriEdge → Bool | IsTiling R {e | ζ e = true}}
        {ζ | ∀ e ∈ E, ζ (v +ᵥ e) = ω' e} := by
  rw [← measureReal_eq_measureReal_iff, measureReal_def, measureReal_def,
    Probability.uniformOn_toReal, Probability.uniformOn_toReal]
  simp only [Nat.card_coe_set_eq, ncard_setOf_isTiling_inter_cylinder_eq hω hω' hE]

end TauCeti
