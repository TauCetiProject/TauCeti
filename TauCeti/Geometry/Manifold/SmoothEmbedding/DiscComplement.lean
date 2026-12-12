/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complements of embedded discs

Two smooth embeddings of the open unit ball into a Hausdorff manifold give two closed
radius-`1/2` disc images. Their complement is open. The original radial collar stays in
that complement when the two embedding images are disjoint.

## References

* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ}

/-- The closed radius-`1/2` disc lies in the open unit ball. -/
def halfDiscInclusion (p : closedBall (0 : (EuclideanSpace ℝ (Fin n))) (1 / 2)) :
  TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n)) :=
  ⟨p, TauCeti.mem_unitBallOpens.2 ((mem_closedBall_zero_iff.1 p.property).trans_lt (by norm_num))⟩

/-- The inclusion of the half-disc keeps its original Euclidean coordinates. -/
@[simp]
theorem coe_halfDiscInclusion (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :
    (halfDiscInclusion p : EuclideanSpace ℝ (Fin n)) = p := by
  simp [halfDiscInclusion]

section Complement

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The literal open complement of the two supplied closed radius-`1/2` discs. -/
def twoDiscComplementOpens
    (f : Fin 2 → SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (unitBallOpens (EuclideanSpace ℝ (Fin n))) M) : Opens M :=
  ⟨(range (f 0 ∘ halfDiscInclusion) ∪ range (f 1 ∘ halfDiscInclusion))ᶜ, by
    have hc (i : Fin 2) : Continuous (f i ∘ halfDiscInclusion) :=
      (f i).contMDiff.continuous.comp (continuous_subtypeVal.subtype_mk _)
    exact ((isCompact_range (hc 0)).union (isCompact_range (hc 1))).isClosed.isOpen_compl⟩

/-- The underlying set is the complement of the two closed disc images. -/
theorem coe_twoDiscComplementOpens
    (f : Fin 2 → SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (unitBallOpens (EuclideanSpace ℝ (Fin n))) M) :
    (twoDiscComplementOpens f : Set M) =
      (range (f 0 ∘ halfDiscInclusion) ∪ range (f 1 ∘ halfDiscInclusion))ᶜ := by
  simp only [twoDiscComplementOpens, Opens.coe_mk]

/-- Membership in the literal complement of the two supplied closed discs. -/
@[simp]
theorem mem_twoDiscComplementOpens
    (f : Fin 2 → SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (unitBallOpens (EuclideanSpace ℝ (Fin n))) M)
    (x : M) :
    x ∈ twoDiscComplementOpens f ↔
      x ∉ range (f 0 ∘ halfDiscInclusion) ∧
        x ∉ range (f 1 ∘ halfDiscInclusion) := by
  rw [← SetLike.mem_coe]
  simp only [twoDiscComplementOpens, Opens.coe_mk, mem_compl_iff, mem_union, not_or]

end Complement

/-- The original radial collar point `((1+s)/2) • z` in the open unit ball. -/
def discCollarPoint (z : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (s : Ioo (0 : ℝ) 1) :
    TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin n)) :=
  ⟨((1 + (s : ℝ)) / 2) • (z : (EuclideanSpace ℝ (Fin n))), TauCeti.mem_unitBallOpens.2 (by
    rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [s.property.1])]
    linarith [s.property.2])⟩

/-- The radial collar point retains the supplied Euclidean coordinates. -/
@[simp]
theorem coe_discCollarPoint (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : Ioo (0 : ℝ) 1) :
    (discCollarPoint z s : EuclideanSpace ℝ (Fin n)) = ((1 + (s : ℝ)) / 2) • (z : _) := by
  rfl

/-- The Euclidean radius of an original collar point is `(1+s)/2`. -/
theorem norm_discCollarPoint (z : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (s : Ioo (0 :
    ℝ) 1) :
    ‖(discCollarPoint z s : (EuclideanSpace ℝ (Fin n)))‖ = (1 + (s : ℝ)) / 2 := by
  simp only [coe_discCollarPoint, norm_smul, norm_eq_of_mem_sphere z, mul_one,
    Real.norm_eq_abs]
  exact abs_of_pos (by linarith [s.property.1])

/-- An original collar point lies outside its own closed half-disc and outside the other
closed disc when the two full embedding images are disjoint. -/
theorem discCollarPoint_mem_twoDiscComplementOpens
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : Fin 2 → SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (unitBallOpens (EuclideanSpace ℝ (Fin n))) M)
    (hfd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (i : Fin 2) (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : Ioo (0 : ℝ) 1) :
    f i (discCollarPoint z s) ∈ twoDiscComplementOpens f := by
  have hnot (j : Fin 2) :
      f i (discCollarPoint z s) ∉ range (f j ∘ halfDiscInclusion) := by
    rintro ⟨p, hp⟩
    by_cases hij : i = j
    · subst j
      have he : halfDiscInclusion p = discCollarPoint z s :=
        (f i).isEmbedding.injective hp
      have hn := mem_closedBall_zero_iff.1 p.property
      rw [← coe_halfDiscInclusion p, he, norm_discCollarPoint] at hn
      linarith [s.property.1]
    · exact Set.disjoint_left.1 (hfd hij) (mem_range_self _) ⟨halfDiscInclusion p, hp⟩
  exact (mem_twoDiscComplementOpens f _).2 ⟨hnot 0, hnot 1⟩

end TauCeti
