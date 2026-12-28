/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.PoincareHopf
public import TauCeti.Topology.VectorBundle.Section.Turaev
import TauCeti.Geometry.Manifold.VectorField.Zero.Removal

/-!
# The class of vector fields obtained from a Morse gradient by cancelling critical points

Let `f` be a Morse function on a Riemannian three-manifold `M` whose critical points are grouped in
pairs, each pair lying in an embedded ball and consisting of two critical points whose Morse indices
have opposite parity, with disjoint balls (`TauCeti.CancellingBalls`). The gradient of `f` has a
zero of index `(-1) ^ k` at a critical point of Morse index `k`, so its indices in each ball cancel,
and the gradient can be changed inside the balls to a continuous nowhere vanishing vector field
(`TauCeti.CancellingBalls.exists_continuous_ne_zero`, valid in every dimension at least three).
In dimension three any two such modifications have the same class for Turaev's homology relation,
and this common class is `TauCeti.CancellingBalls.vectorFieldClass`
(`TauCeti.CancellingBalls.vectorFieldClass_eq_mk`).

This is the construction by which Ozsváth and Szabó associate a vector field with an intersection
point `x` of the two tori of a pointed Heegaard diagram of `M`. There the balls are neighbourhoods
of gradient trajectories: those determined by `x`, joining the critical points of index one to those
of index two, and the one through the basepoint, joining the minimum to the maximum. Here the balls
are given, and the dependence of the class on them is not studied.

## Main definitions

* `TauCeti.CancellingBalls`: disjoint embedded balls, each containing exactly two critical points,
  of Morse indices of opposite parity, and together containing all critical points.
* `TauCeti.CancellingBalls.vectorFieldClass`: the class of the nowhere vanishing vector fields which
  agree with the gradient outside the balls.

## Main results

* `TauCeti.CancellingBalls.exists_continuous_ne_zero`: such vector fields exist.
* `TauCeti.CancellingBalls.vectorFieldClass_eq_mk`: they all have the same class.
* `TauCeti.CancellingBalls.nonvanishingHomotopicOn_compl`: vector fields which agree with the
  gradient outside two systems of balls are homotopic there through fields without zeros.
* `TauCeti.CancellingBalls.finite`: there are finitely many balls when there are finitely many
  critical points.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  arXiv:math/0101206, Section 2.6.
* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
-/

public section

noncomputable section

open Bundle Function Metric Module Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- **Balls pairing the critical points of a function.** A family of embeddings of the unit ball of
`ℝᵈ` in `M`, each the restriction of an injective `C¹` local diffeomorphism `ℝᵈ → M`, with disjoint
images of the closed balls, such that each open ball contains exactly two critical points of `f`,
whose Morse indices have opposite parity, and every critical point lies in one of the open balls. -/
structure CancellingBalls (f : M → ℝ) (d : ℕ) (ι : Type*) where
  /-- The embeddings, defined on the whole of `ℝᵈ`. -/
  toFun : ι → EuclideanSpace ℝ (Fin d) → M
  /-- Each embedding is a `C¹` local diffeomorphism. -/
  isLocalDiffeomorph_toFun : ∀ i, IsLocalDiffeomorph (𝓡 d) I 1 (toFun i)
  /-- Each embedding is injective. -/
  injective_toFun : ∀ i, Injective (toFun i)
  /-- The images of the closed unit balls are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on fun i ↦ toFun i '' closedBall 0 1)
  /-- Each open ball contains exactly two critical points, of Morse indices of opposite parity. -/
  exists_inter_criticalPoints : ∀ i, ∃ x y, toFun i '' ball 0 1 ∩ criticalPoints I f = {x, y} ∧
    Odd (manifoldMorseIndex I f x + manifoldMorseIndex I f y)
  /-- Every critical point lies in one of the open balls. -/
  criticalPoints_subset : criticalPoints I f ⊆ ⋃ i, toFun i '' ball 0 1

namespace CancellingBalls

variable {I} {f : M → ℝ} {d : ℕ} {ι : Type*} (B : CancellingBalls I f d ι)

/-- The union of the open balls. -/
def support : Set M := ⋃ i, B.toFun i '' ball 0 1

theorem support_def : B.support = ⋃ i, B.toFun i '' ball 0 1 := (rfl)

include B in
/-- A function with finitely many critical points has finitely many cancelling balls: the balls are
disjoint and each contains a critical point. -/
protected theorem finite (h : (criticalPoints I f).Finite) : Finite ι := by
  have hdisj : Pairwise fun i j ↦ Disjoint (B.toFun i '' ball 0 1 ∩ criticalPoints I f)
      (B.toFun j '' ball 0 1 ∩ criticalPoints I f) := fun i j hij ↦
    (B.pairwise_disjoint hij).mono (inter_subset_left.trans (image_mono ball_subset_closedBall))
      (inter_subset_left.trans (image_mono ball_subset_closedBall))
  refine finite_univ_iff.1 (((finite_iUnion_iff hdisj).1
    (h.subset (iUnion_subset fun _ ↦ inter_subset_right))).2.subset fun i _ ↦ ?_)
  obtain ⟨x, y, hxy, -⟩ := B.exists_inter_criticalPoints i
  exact (hxy ▸ insert_nonempty x {y} : (B.toFun i '' ball 0 1 ∩ criticalPoints I f).Nonempty)

/-- **Two modifications of a Morse gradient are homotopic outside the balls.** Let `V` and `W` be
vector fields which agree with the gradient of `f` outside the open balls of two systems `B` and
`B'` of cancelling balls, with `V` continuous outside these balls. Then `V` and `W` agree outside
the union of these balls, where the gradient has no zeros, and so are homotopic there through
sections without zeros. -/
theorem nonvanishingHomotopicOn_compl [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {ι' : Type*} (B' : CancellingBalls I f d ι')
    {V W : ∀ x : M, TangentSpace I x}
    (hV : ContinuousOn (fun x ↦ (V x : TangentBundle I M)) (B.support ∪ B'.support)ᶜ)
    (h : ∀ x ∉ B.support, V x = Manifold.mgradient I f x)
    (h' : ∀ x ∉ B'.support, W x = Manifold.mgradient I f x) :
    NonvanishingHomotopicOn E (B.support ∪ B'.support)ᶜ V W := by
  have hV₀ : ∀ x ∈ (B.support ∪ B'.support)ᶜ, V x ≠ 0 := fun x hx h₀ ↦
    hx (.inl (B.criticalPoints_subset (mem_criticalPoints.2
      (Manifold.mgradient_eq_zero_iff.1 ((h x fun hB ↦ hx (.inl hB)).symm.trans h₀)))))
  exact (NonvanishingHomotopicOn.refl hV hV₀).congr (fun _ _ ↦ rfl) fun x hx ↦
    (h x fun hB ↦ hx (.inl hB)).trans (h' x fun hB ↦ hx (.inr hB)).symm

variable [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [Finite ι]

/-- **A Morse gradient can be made nowhere zero inside cancelling balls.** Let `f` be a Morse
function on a Riemannian manifold of dimension `d ≥ 3`, whose critical points are paired by finitely
many cancelling balls. Then some continuous nowhere vanishing vector field agrees with the gradient
of `f` outside the open balls. -/
theorem exists_continuous_ne_zero (hd : 3 ≤ d) (hf : IsMorse I f) :
    ∃ W : ∀ x : M, TangentSpace I x, Continuous (fun x ↦ (W x : TangentBundle I M)) ∧
      (∀ x, W x ≠ 0) ∧ ∀ x ∉ B.support, W x = Manifold.mgradient I f x := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have hzero (x : M) : Manifold.mgradient I f x = 0 ↔ x ∈ criticalPoints I f := by
    rw [mem_criticalPoints, Manifold.mgradient_eq_zero_iff]
  refine exists_continuous_ne_zero_of_finsum_zeroSign_eq_zero hd B.isLocalDiffeomorph_toFun
    B.injective_toFun B.pairwise_disjoint
    (Manifold.mdifferentiable_mgradient (hf.contMDiff.of_le (by norm_num))).continuous
    (fun x ↦ hf.zeroDet_mgradient_ne_zero) (fun x hx ↦ B.criticalPoints_subset ((hzero x).1 hx))
    fun i ↦ ?_
  obtain ⟨x, y, hxy, hodd⟩ := B.exists_inter_criticalPoints i
  have hset : B.toFun i '' ball 0 1 ∩ {x | Manifold.mgradient I f x = 0} = {x, y} := by
    rw [← hxy]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, hzero]
  have hmem {z : M} (hz : z ∈ ({x, y} : Set M)) : Manifold.mgradient I f z = 0 :=
    (hzero z).2 (hxy ▸ hz : z ∈ _ ∩ criticalPoints I f).2
  -- The two critical points are distinct, and the gradient has opposite indices at them.
  have hne : x ≠ y := by
    rintro rfl
    exact Nat.not_odd_iff_even.2 (Even.add_self _) hodd
  rw [hset, finsum_mem_pair hne, hf.zeroSign_mgradient (hmem (by simp)),
    hf.zeroSign_mgradient (hmem (by simp))]
  rcases Nat.even_or_odd (manifoldMorseIndex I f x) with h | h
  · rw [h.neg_one_pow, ((Nat.odd_add'.1 hodd).2 h).neg_one_pow, add_neg_cancel]
  · rw [h.neg_one_pow, ((Nat.odd_add.1 hodd).1 h).neg_one_pow, neg_add_cancel]

/-- **The class of a Morse gradient modified inside cancelling balls.** For a Morse function on a
Riemannian three-manifold whose critical points are paired by finitely many cancelling balls, this
is the class, for Turaev's homology relation, of the continuous nowhere vanishing vector fields
which agree with the gradient outside the open balls. -/
def vectorFieldClass (B : CancellingBalls I f 3 ι) (hf : IsMorse I f) :
    VectorFieldClass E (TangentSpace I : M → Type _) :=
  .ofModification (Manifold.mgradient I f) B.support (B.exists_continuous_ne_zero le_rfl hf)

/-- **The class does not depend on the modification.** Every continuous nowhere vanishing vector
field which agrees with the gradient outside the open balls represents
`TauCeti.CancellingBalls.vectorFieldClass`. -/
theorem vectorFieldClass_eq_mk (B : CancellingBalls I f 3 ι) (hf : IsMorse I f)
    {W : ∀ x : M, TangentSpace I x} (hW : Continuous fun x ↦ (W x : TangentBundle I M))
    (hW₀ : ∀ x, W x ≠ 0) (h : ∀ x ∉ B.support, W x = Manifold.mgradient I f x) :
    B.vectorFieldClass hf = .mk hW hW₀ := by
  have hκ (i : ι) : IsOpenEmbedding (B.toFun i) := .of_continuous_injective_isOpenMap
    (B.isLocalDiffeomorph_toFun i).contMDiff.continuous (B.injective_toFun i)
      (B.isLocalDiffeomorph_toFun i).isOpenMap
  have hball (i : ι) : (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ B.toFun i z) ''
      {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = B.toFun i '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  refine VectorFieldClass.ofModification_eq_mk
    (φ := fun i (z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ B.toFun i z)
    (fun i ↦ (hκ i).isEmbedding.comp .subtypeVal) (fun i ↦ ?_) ?_ ?_ _ hW hW₀ h
  · rw [hball]
    exact (hκ i).isOpenMap _ isOpen_ball
  · intro i j hij
    refine (B.pairwise_disjoint hij).mono ?_ ?_ <;> rintro _ ⟨z, rfl⟩ <;>
      exact mem_image_of_mem _ z.property
  · simp only [hball, B.support_def]

end CancellingBalls

end TauCeti
