/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Geometry.Group.WordMetric.Basic
import Mathlib.Data.Fintype.Order

/-!
# Groups with their word metrics

`P.WithWordMetric` places Mathlib's `Group.Generators.normedGroup` on a separate copy of the
group for each generating family `P`. Thus two word metrics can be used simultaneously.
The group equivalence `P.toWithWordMetric` identifies elements of the original group with
points of this space. For arbitrary points, `norm_eq_wordLength` and `dist_eq_wordLength`
compute norms and distances via the inverse equivalence. Any two points are joined by a chain of
steps of length at most `1` (`reflTransGen_dist_le_one`).
Mathlib's `isometry_mul_left` gives left invariance, and
`dist_self_mul_right` with `norm_toWithWordMetric` computes the displacement of right
multiplication.

For finite families the spaces are proper, they are bounded only when the group is finite, and the
change of generators is bi-Lipschitz (Drutu and Kapovich, *Geometric Group Theory*, §7.9 and
Exercise 7.83).
-/

public section

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Group.Generators G ι)

/-- A copy of the group carrying the word metric for `P`. -/
@[to_additive /-- A copy of the additive group carrying the word metric for `P`. -/]
def WithWordMetric (_P : Group.Generators G ι) := G

/-- The norm on this copy is word length. -/
@[no_expose, to_additive /-- The norm on this additive copy is word length. -/]
noncomputable instance : NormedGroup P.WithWordMetric := P.normedGroup

/-- Identify the original group with the copy carrying the word metric. -/
@[to_additive /-- Identify the original additive group with its word metric copy. -/]
noncomputable def toWithWordMetric : G ≃* P.WithWordMetric := MulEquiv.refl G

/-- The norm of a group element in the word metric is its word length. -/
@[to_additive (attr := simp) /-- The norm in the additive word metric is word length. -/]
theorem norm_toWithWordMetric (g : G) : ‖P.toWithWordMetric g‖ = (P.wordLength g : ℝ) :=
  -- The equivalence is the identity and the norm projection of P.normedGroup is P.groupNorm.
  (rfl)

/-- The distance from `g` to `h` in the word metric is the word length of `g⁻¹ * h`. -/
@[to_additive (attr := simp)
/-- The distance from `g` to `h` in the additive word metric is the word length of `-g + h`. -/]
theorem dist_toWithWordMetric (g h : G) :
    dist (P.toWithWordMetric g) (P.toWithWordMetric h) = (P.wordLength (g⁻¹ * h) : ℝ) := by
  rw [dist_eq_norm_inv_mul, ← map_inv, ← map_mul, norm_toWithWordMetric]

/-- The norm of a point is the word length of its preimage in the group. -/
@[to_additive /-- The norm of a point is the word length of its preimage in the additive group. -/]
theorem norm_eq_wordLength (x : P.WithWordMetric) :
    ‖x‖ = (P.wordLength (P.toWithWordMetric.symm x) : ℝ) := by
  simpa only [MulEquiv.apply_symm_apply] using P.norm_toWithWordMetric (P.toWithWordMetric.symm x)

/-- Distance is the word length of `g⁻¹ * h` for the preimages `g` and `h` of the two points. -/
@[to_additive /-- Distance is the word length of `-g + h` for the preimages `g` and `h`. -/]
theorem dist_eq_wordLength (x y : P.WithWordMetric) :
    dist x y = (P.wordLength ((P.toWithWordMetric.symm x)⁻¹ * P.toWithWordMetric.symm y) : ℝ) := by
  simpa only [MulEquiv.apply_symm_apply] using
    P.dist_toWithWordMetric (P.toWithWordMetric.symm x) (P.toWithWordMetric.symm y)

/-- Any two points of a word metric are joined by a finite sequence of points with consecutive
distances at most `1`. -/
@[to_additive /-- Any two points of an additive word metric are joined by a finite sequence of
points with consecutive distances at most `1`. -/]
theorem reflTransGen_dist_le_one (x y : P.WithWordMetric) :
    Relation.ReflTransGen (fun a b ↦ dist a b ≤ 1) x y := by
  obtain ⟨l, hl⟩ :=
    P.wordProd_surjective ((P.toWithWordMetric.symm x)⁻¹ * P.toWithWordMetric.symm y)
  -- Multiply `x` by the successive prefixes of a word for `x⁻¹ * y`.
  have hchain (k : ℕ) : Relation.ReflTransGen (fun a b ↦ dist a b ≤ 1) x
      (x * P.toWithWordMetric (P.wordProd (l.take k))) := by
    induction k with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ k ih =>
      refine ih.tail ?_
      rw [dist_mul_left, P.dist_toWithWordMetric]
      exact_mod_cast P.wordLength_inv_wordProd_take_mul_wordProd_take_succ l k
  simpa [hl] using hchain l.length

/-- Every closed ball for a finite generating family is finite, at any real radius. -/
@[to_additive /-- Every closed ball for a finite additive generating family is finite. -/]
theorem finite_closedBall [Finite ι] (x : P.WithWordMetric) (r : ℝ) :
    (Metric.closedBall x r).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  let g := P.toWithWordMetric.symm x
  refine ((P.finite_setOf_wordLength_le n).image (fun a => P.toWithWordMetric (g * a))).subset ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_comm, P.dist_eq_wordLength] at hy
  exact ⟨g⁻¹ * P.toWithWordMetric.symm y, Nat.cast_le.mp (hy.trans hn.le), by simp⟩

/-- The word metric of a finite generating family is bounded exactly when the group is finite. -/
@[to_additive /-- The additive word metric of a finite generating family is bounded exactly when
the group is finite. -/]
theorem boundedSpace_withWordMetric_iff [Finite ι] : BoundedSpace P.WithWordMetric ↔ Finite G := by
  rw [P.toWithWordMetric.toEquiv.finite_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (1 : P.WithWordMetric)).1
    (Bornology.isBounded_univ.2 ‹_›)
  exact Set.finite_univ_iff.1 ((P.finite_closedBall 1 r).subset hr)

/-- A word metric from a finite family is proper. -/
@[to_additive /-- An additive word metric from a finite family is proper. -/]
instance [Finite ι] : ProperSpace P.WithWordMetric where
  isCompact_closedBall x r := (P.finite_closedBall x r).isCompact

/-- A homomorphism is Lipschitz for the word metrics if the images of the source
generators have uniformly bounded target word length. -/
@[to_additive /-- Uniformly bounded images of additive generators give a Lipschitz map. -/]
theorem lipschitzWith_map (Q : Group.Generators H κ) (f : G →* H) {M : ℕ}
    (hf : ∀ i, Q.wordLength (f (P.val i)) ≤ M) :
    LipschitzWith M (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  let F := Q.toWithWordMetric.toMonoidHom.comp (f.comp P.toWithWordMetric.symm.toMonoidHom)
  have hF : ∀ x, ‖F x‖ ≤ (M : ℝ) * ‖x‖ := by
    intro x
    rw [P.norm_eq_wordLength x]
    simp only [F, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      norm_toWithWordMetric]
    exact_mod_cast P.wordLength_map_le_mul Q f hf (P.toWithWordMetric.symm x)
  simpa [F, MonoidHom.coe_comp] using MonoidHomClass.lipschitz_of_bound F M hF

/-- A homomorphism that preserves word lengths is an isometry for the word metrics. -/
@[to_additive /-- An additive homomorphism that preserves word lengths is an isometry for the word
metrics. -/]
theorem isometry_map (Q : Group.Generators H κ) (f : G →* H)
    (hf : ∀ g, Q.wordLength (f g) = P.wordLength g) :
    Isometry (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  let F := Q.toWithWordMetric.toMonoidHom.comp (f.comp P.toWithWordMetric.symm.toMonoidHom)
  have hF (x : P.WithWordMetric) : ‖F x‖ = ‖x‖ := by
    simp [F, norm_toWithWordMetric, hf, P.norm_eq_wordLength]
  simpa [F, MonoidHom.coe_comp] using MonoidHomClass.isometry_of_norm F hF

/-- The identity on the underlying group is Lipschitz from a finite generating family
to any other family. -/
@[to_additive /-- Change of additive generators is Lipschitz for a finite source family. -/]
theorem lipschitzWith_toWithWordMetric_symm_trans_toWithWordMetric
    [Finite ι] (Q : Group.Generators G κ) :
    LipschitzWith (↑(⨆ i, Q.wordLength (P.val i)) : NNReal)
      (P.toWithWordMetric.symm.trans Q.toWithWordMetric) := by
  simpa only [MulEquiv.coe_trans, MonoidHom.coe_id, Function.id_comp] using
    P.lipschitzWith_map Q (MonoidHom.id G)
      (Finite.le_ciSup (fun j => Q.wordLength (P.val j)))

/-- The reverse bound needs only finiteness of the target family. Together the two
bounds give a bi-Lipschitz equivalence for finite families. -/
@[to_additive /-- The reverse bound for change of additive generators. -/]
theorem antilipschitzWith_toWithWordMetric_symm_trans_toWithWordMetric
    [Finite κ] (Q : Group.Generators G κ) :
    AntilipschitzWith (↑(⨆ i, P.wordLength (Q.val i)) : NNReal)
      (P.toWithWordMetric.symm.trans Q.toWithWordMetric) :=
  (Q.lipschitzWith_toWithWordMetric_symm_trans_toWithWordMetric P).to_rightInverse
    fun x => by simp

end Group.Generators
