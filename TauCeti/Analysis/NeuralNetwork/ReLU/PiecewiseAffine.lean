/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Basic
public import TauCeti.Geometry.Neuromanifold.Activation.PiecewiseAffine
import TauCeti.Geometry.Neuromanifold.MLP.PiecewiseAffine

/-!
# ReLU networks compute piecewise affine functions

On each closed coordinate orthant, the rectifier is a linear projection. Composing its
finite polyhedral cover with the affine layers gives a finite cover for every prefix of a
network, including the vector-valued output. In particular, every scalar function computed
by the network is piecewise affine and hence continuous by `IsPiecewiseAffineOn.continuousOn`.

This is the forward direction of Theorem 2.1 of Arora, Basu, Mianjy and Mukherjee,
*Understanding Deep Neural Networks with Rectified Linear Units*.

For functions of one real variable, `AffineOffFinset` records a finite set outside which
the function is affine on each open interval. These sets can be enlarged by
`AffineOffFinset.mono` and combined under linear combinations by
`AffineOffFinset.linearCombination`, using `Set.Ioo` and unions of `Finset`s.
-/

public section

open Set

namespace TauCeti

open Neuromanifold

variable {L n : ℕ} {d : Fin (L + 1) → ℕ}

private theorem isPiecewiseAffineOn_reluSpec_activation (j : Fin L) (hj : j.val + 1 < L) :
    IsPiecewiseAffineOn
      (activation (ι := Fin ((reluSpec d).width j.succ))
        ((reluSpec d).activation ⟨j.val, by omega⟩) ()) univ := by
  simp only [reluSpec_activation, ← reluActivation_def, isPiecewiseAffineOn_reluActivation]

/-- Every vector-valued prefix of a ReLU network is affine on the cells of a finite
polyhedral cover of the input space. This includes the final, unrectified output. -/
theorem isPiecewiseAffineOn_evalPrefix_reluSpec (θ : (reluSpec d).Parameters)
    (i : Fin (L + 1)) :
    IsPiecewiseAffineOn (fun x => (reluSpec d).evalPrefix θ x i) univ :=
  (reluSpec d).isPiecewiseAffineOn_evalPrefix θ isPiecewiseAffineOn_reluSpec_activation i

/-- A scalar function computed by a ReLU network agrees with a continuous affine map on
each cell of a finite cover of the whole input space by convex polyhedra. -/
theorem isPiecewiseAffineOn_of_reluNetComputes {f : (Fin n → ℝ) → ℝ}
    (hf : ReLUNetComputes d f) : IsPiecewiseAffineOn f univ := by
  obtain ⟨rfl, hout, θ, hθ⟩ := hf
  let output : (Fin (d (Fin.last L)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (Fin.cast hout.symm 0)
  have houtput (y : Fin (d (Fin.last L)) → ℝ) :
      output.toContinuousAffineMap y = y (Fin.cast hout.symm 0) := by
    simp only [ContinuousLinearMap.coe_toContinuousAffineMap, output,
      ContinuousLinearMap.proj_apply]
  have hrealize :=
    (reluSpec d).isPiecewiseAffineOn_realize θ isPiecewiseAffineOn_reluSpec_activation
  refine ((isPiecewiseAffineOn_continuousAffineMap output.toContinuousAffineMap univ).comp
    hrealize (mapsTo_univ _ _)).congr ?_
  intro x _
  calc
    -- After substituting the input width, the input cast reduces to the identity.
    f x = (reluSpec d).realize θ x (Fin.cast hout.symm 0) := (hθ x).symm
    _ = output.toContinuousAffineMap ((reluSpec d).realize θ x) := (houtput _).symm

/-- `AffineOffFinset g s` means that on each open interval disjoint from `s`,
the function `g` agrees with a map of the form `fun x => c * x + e`. -/
def AffineOffFinset (g : ℝ → ℝ) (s : Finset ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
    ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b)

/-- `AffineOffFinset` is exactly the affine interval condition away from the finite set.
This is not a simp lemma: keeping the predicate intact lets closure lemmas match it
without expanding it into a quantified formula. -/
theorem affineOffFinset_iff {g : ℝ → ℝ} {s : Finset ℝ} :
    AffineOffFinset g s ↔
      ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
        ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b) :=
  Iff.rfl

/-- Enlarging the allowed breakpoint set from `s` to `t` preserves `AffineOffFinset`. -/
theorem AffineOffFinset.mono {g : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hst : s ⊆ t) : AffineOffFinset g t := by
  apply affineOffFinset_iff.mpr
  intro a b hab
  have hsub : (s : Set ℝ) ⊆ (t : Set ℝ) := Finset.coe_subset.mpr hst
  exact (affineOffFinset_iff.mp hg) (hab.mono_right hsub)

/-- A linear combination of `g` and `h` is affine off the union of their allowed
breakpoint sets `s` and `t`. -/
theorem AffineOffFinset.linearCombination {g h : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hh : AffineOffFinset h t) (u v : ℝ) :
    AffineOffFinset (fun x => u * g x + v * h x) (s ∪ t) := by
  have hg_union : AffineOffFinset g (s ∪ t) := hg.mono Finset.subset_union_left
  have hh_union : AffineOffFinset h (s ∪ t) := hh.mono Finset.subset_union_right
  intro a b hab
  obtain ⟨c, e, hg_eq⟩ := hg_union hab
  obtain ⟨d, f, hh_eq⟩ := hh_union hab
  refine ⟨u * c + v * d, u * e + v * f, ?_⟩
  intro x hx
  calc
    u * g x + v * h x = u * (c * x + e) + v * (d * x + f) := by
      rw [hg_eq hx, hh_eq hx]
    _ = (u * c + v * d) * x + (u * e + v * f) := by ring

/-- Absolute value is affine on intervals avoiding its breakpoint at zero. -/
example : AffineOffFinset (fun x => |x|) {0} := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · refine ⟨1, 0, ?_⟩
    intro x hx
    simpa only [one_mul, add_zero] using abs_of_nonneg (ha.trans hx.1.le)
  · have hb : b ≤ 0 := by
      by_contra! hb
      exact Set.disjoint_left.mp hab ⟨lt_of_not_ge ha, hb⟩ (by simp)
    refine ⟨-1, 0, ?_⟩
    intro x hx
    simpa only [neg_mul, one_mul, add_zero] using abs_of_nonpos (hx.2.le.trans hb)

/-- Absolute value cannot be affine on an interval containing `-1`, `0`, and `1`. -/
example : ¬ AffineOffFinset (fun x => |x|) ∅ := by
  intro h
  have hd : Disjoint (Ioo (-2 : ℝ) 2) ((∅ : Finset ℝ) : Set ℝ) := by simp
  obtain ⟨c, e, heq⟩ := h hd
  have hneg := heq (x := -1) (by norm_num [mem_Ioo])
  have hzero := heq (x := 0) (by norm_num [mem_Ioo])
  have hpos := heq (x := 1) (by norm_num [mem_Ioo])
  norm_num at hneg hzero hpos
  linarith

end TauCeti
