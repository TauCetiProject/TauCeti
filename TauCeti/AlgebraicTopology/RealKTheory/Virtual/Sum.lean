/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Family
public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Orthogonal

/-!
# Orthogonal sum as a continuous functor

A finite set of labels specifies a functor from the orthogonal family category to
the stabilization category. On objects and on each of the three operators of an
arrow, this functor adds the corresponding operators over those labels.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace TauCeti.RealKTheory.Virtual

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Fam

variable {n : ℕ} (X : Fam E n) (s : Finset (Fin n))

theorem orthP : (s : Set (Fin n)).Pairwise (fun i j ↦ (X.x i).p * (X.x j).p = 0) :=
  fun i _ j _ h ↦ (X.ortho i j h).1

theorem orthQ : (s : Set (Fin n)).Pairwise (fun i j ↦ (X.x i).q * (X.x j).q = 0) :=
  fun i _ j _ h ↦ (X.ortho i j h).2

/-- Sum of summands of both gradings over the chosen labels. -/
def sum : Pair E where
  p := ∑ i ∈ s, (X.x i).p
  q := ∑ i ∈ s, (X.x i).q
  hp := IsStarProjection.sum (fun i _ ↦ (X.x i).hp)
    (starOrtho_of_mul_eq_zero (fun i _ ↦ (X.x i).hp.isSelfAdjoint) (X.orthP s))
  hq := IsStarProjection.sum (fun i _ ↦ (X.x i).hq)
    (starOrtho_of_mul_eq_zero (fun i _ ↦ (X.x i).hq.isSelfAdjoint) (X.orthQ s))
  fp := finiteDimensional_sum s (fun i _ ↦ (X.x i).fp)
  fq := finiteDimensional_sum s (fun i _ ↦ (X.x i).fq)

variable {X Y Z : Fam E n}

private theorem adj_qv {A B : Pair E} (f : Emb A B) : star f.v * B.q = star f.v := by
  simpa only [star_mul, B.hq.isSelfAdjoint.star_eq] using congrArg star f.qv

private theorem adj_qw {A B : Pair E} (f : Emb A B) : star f.w * B.q = star f.w := by
  simpa only [star_mul, B.hq.isSelfAdjoint.star_eq] using congrArg star f.qw

/-- Sum of the embeddings and their complement identifications. -/
def sumMap (f : X ⟶ Y) : X.sum s ⟶ Y.sum s where
  u := ∑ i ∈ s, Emb.u (f i)
  v := ∑ i ∈ s, Emb.v (f i)
  w := ∑ i ∈ s, Emb.w (f i)
  uu := by
    rw [star_sum, mul_sum_of_support (Y.orthP s) (fun i _ ↦ Emb.star_pu (f i)) (fun i _ ↦ Emb.pu _)]
    exact Finset.sum_congr rfl fun i _ ↦ Emb.uu (f i)
  vv := by
    rw [star_sum, mul_sum_of_support (Y.orthQ s) (fun i _ ↦ adj_qv (f i)) (fun i _ ↦ Emb.qv (f i))]
    exact Finset.sum_congr rfl fun i _ ↦ Emb.vv (f i)
  ww := by
    rw [star_sum, star_sum,
      mul_sum_of_support (Y.orthQ s) (fun i _ ↦ adj_qw (f i)) (fun i _ ↦ Emb.qw (f i)),
      mul_sum_of_support (X.orthP s) (fun i _ ↦ Emb.up (f i)) (fun i _ ↦ Emb.star_up (f i))]
    simp only [Emb.ww, Finset.sum_sub_distrib, sum]
  ww' := by
    rw [star_sum, star_sum,
      mul_sum_of_support (Y.orthP s) (fun i _ ↦ Emb.wp (f i)) (fun i _ ↦ Emb.star_wp (f i)),
      mul_sum_of_support (X.orthQ s) (fun i _ ↦ Emb.vq (f i)) (fun i _ ↦ Emb.star_vq (f i))]
    simp only [Emb.ww', Finset.sum_sub_distrib, sum]
  up := sum_right_support (X.orthP s) (fun i _ ↦ Emb.up (f i))
  pu := sum_left_support (Y.orthP s) (fun i _ ↦ Emb.pu (f i))
  vq := sum_right_support (X.orthQ s) (fun i _ ↦ Emb.vq (f i))
  qv := sum_left_support (Y.orthQ s) (fun i _ ↦ Emb.qv (f i))
  wp := sum_right_support (Y.orthP s) (fun i _ ↦ Emb.wp (f i))
  qw := sum_left_support (Y.orthQ s) (fun i _ ↦ Emb.qw (f i))
  wu := by
    exact (mul_sum_of_support (Y.orthP s) (fun i _ ↦ Emb.wp (f i)) (fun i _ ↦ Emb.pu (f i))).trans
      (Finset.sum_eq_zero fun i _ ↦ Emb.wu (f i))
  vw := by
    rw [star_sum, mul_sum_of_support (Y.orthQ s) (fun i _ ↦ adj_qv (f i)) (fun i _ ↦ Emb.qw (f i))]
    exact Finset.sum_eq_zero fun i _ ↦ Emb.vw (f i)

@[simp] theorem sumMap_id (X : Fam E n) : sumMap s (𝟙 X) = 𝟙 (X.sum s) := by
  apply Emb.ext
  · rfl
  · rfl
  · exact Finset.sum_eq_zero fun i _ ↦ Emb.id_w (X.x i)

theorem sumMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    sumMap s (f ≫ g) = sumMap s f ≫ sumMap s g := by
  apply Emb.ext
  · exact (mul_sum_of_support (Y.orthP s) (fun i _ ↦ Emb.up (g i)) (fun i _ ↦ Emb.pu (f i))).symm
  · exact (mul_sum_of_support (Y.orthQ s) (fun i _ ↦ Emb.vq (g i)) (fun i _ ↦ Emb.qv (f i))).symm
  · rw [Emb.comp_w]
    simp only [sumMap, star_sum]
    rw [mul_sum_of_support (Y.orthQ s) (fun i _ ↦ Emb.vq (g i)) (fun i _ ↦ Emb.qw (f i)),
      mul_sum_of_support (Y.orthP s) (a := fun i ↦ Emb.v (g i) * Emb.w (f i))
        (fun i _ ↦ by rw [mul_assoc, Emb.wp]) (fun i _ ↦ Emb.star_up (g i)),
      ← Finset.sum_add_distrib]
    rfl

theorem continuous_sumMap (X Y : Fam E n) :
    Continuous fun f : X ⟶ Y ↦ (show X.sum s ⟶ Y.sum s from sumMap s f) := by
  have hc (i : Fin n) := Emb.continuous_iff.mp
    (continuous_apply (A := fun i ↦ X.x i ⟶ Y.x i) i)
  exact Emb.continuous_iff.mpr ⟨continuous_finsetSum s fun i _ ↦ (hc i).1,
    continuous_finsetSum s fun i _ ↦ (hc i).2.1, continuous_finsetSum s fun i _ ↦ (hc i).2.2⟩

end Fam

end TauCeti.RealKTheory.Virtual
end
end
