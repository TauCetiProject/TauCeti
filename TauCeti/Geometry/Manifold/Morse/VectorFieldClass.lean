/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.PoincareHopf
public import TauCeti.Topology.VectorBundle.Section.Turaev
import TauCeti.Analysis.Normed.Group.BallSphere
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.FiniteSubsetBall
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

The class depends neither on the balls nor on the metric, in the following sense.

* Two systems of cancelling balls give the same class if the two critical points in each ball of the
  first are joined by a connected set, such as a trajectory of the gradient, which lies in this ball
  and in a ball of the second (`TauCeti.CancellingBalls.vectorFieldClass_eq_of_isPreconnected`).
  Indeed there is then a third system, whose balls lie in balls of both
  (`TauCeti.CancellingBalls.exists_image_ball_subset`).
* If there is at least one ball, every continuous nowhere vanishing vector field along which `f`
  increases outside the balls represents the class
  (`TauCeti.CancellingBalls.vectorFieldClass_eq_mk_of_forall_mvfderiv_pos`). In particular the
  gradients of `f` for two metrics give the same class
  (`TauCeti.CancellingBalls.vectorFieldClass_eq_of_contMDiffRiemannianMetric`).

This is the construction by which Ozsváth and Szabó associate a vector field with an intersection
point `x` of the two tori of a pointed Heegaard diagram of `M`. There the balls are neighbourhoods
of gradient trajectories: those determined by `x`, joining the critical points of index one to those
of index two, and the one through the basepoint, joining the minimum to the maximum. Independence of
the balls says that these trajectories determine the class. Here the balls are given; balls around
trajectories of an adapted pseudo-gradient are constructed in
`TauCeti.IsAdaptedPseudoGradient.exists_cancellingBalls_orbit_subset`.

## Main definitions

* `TauCeti.CancellingBalls`: disjoint embedded balls, each containing exactly two critical points,
  of Morse indices of opposite parity, and together containing all critical points.
* `TauCeti.CancellingBalls.vectorFieldClass`: the class of the nowhere vanishing vector fields which
  agree with the gradient outside the balls.

## Main results

* `TauCeti.CancellingBalls.exists_continuous_ne_zero_of_zeroSign_eq`: a vector field with
  nondegenerate zeros at the critical points, of index given by the parity of the Morse index, can
  be made nowhere zero inside the balls.
* `TauCeti.CancellingBalls.exists_continuous_ne_zero`: such modifications of the gradient exist.
* `TauCeti.CancellingBalls.vectorFieldClass_eq_mk`: they all have the same class.
* `TauCeti.CancellingBalls.vectorFieldClass_eq_mk_of_forall_mvfderiv_pos`: for a nonempty family of
  balls, the class is represented by every continuous nowhere vanishing vector field along which `f`
  increases outside the balls.
* `TauCeti.CancellingBalls.vectorFieldClass_eq_of_contMDiffRiemannianMetric`: for a nonempty family
  of balls, the class does not depend on the metric.
* `TauCeti.CancellingBalls.exists_image_ball_subset`: in dimension at least two, cancelling balls
  can be shrunk into given open sets, one for each ball, if the critical points in each ball lie in
  a connected set contained in the intersection of this ball and its open set.
* `TauCeti.CancellingBalls.vectorFieldClass_eq_of_isPreconnected`: the class does not depend on the
  balls, as long as they contain the same connected sets joining the critical points.
* `TauCeti.nonvanishingHomotopicOn_compl_of_eq_mgradient`: vector fields which agree with the
  gradient outside a set containing the critical points, such as the balls of two systems, are
  homotopic there through fields without zeros.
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

variable {I} in
/-- **Two modifications of a gradient are homotopic where they agree with it.** Let `S` be a set
containing the critical points of `f`, and let `V` and `W` be vector fields which agree with the
gradient of `f` outside `S`, with `V` continuous there. Then `V` and `W` agree outside `S`, where
the gradient has no zeros, and so are homotopic there through sections without zeros. -/
theorem nonvanishingHomotopicOn_compl_of_eq_mgradient [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} {S : Set M}
    (hS : criticalPoints I f ⊆ S) {V W : ∀ x : M, TangentSpace I x}
    (hV : ContinuousOn (fun x ↦ (V x : TangentBundle I M)) Sᶜ)
    (h : ∀ x ∉ S, V x = Manifold.mgradient I f x) (h' : ∀ x ∉ S, W x = Manifold.mgradient I f x) :
    NonvanishingHomotopicOn E Sᶜ V W := by
  have hV₀ : ∀ x ∈ Sᶜ, V x ≠ 0 := fun x hx h₀ ↦
    hx (hS (mem_criticalPoints.2 (Manifold.mgradient_eq_zero_iff.1 ((h x hx).symm.trans h₀))))
  exact (NonvanishingHomotopicOn.refl hV hV₀).congr (fun _ _ ↦ rfl) fun x hx ↦
    (h x hx).trans (h' x hx).symm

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

/-- **Cancelling the zeros of a vector field inside cancelling balls.** Let `V` be a continuous
vector field on a manifold of dimension `d ≥ 3` whose zeros are the critical points of `f`, paired
by finitely many cancelling balls. Let these zeros be nondegenerate, of index `(-1) ^ k` at the
critical points of Morse index `k`, up to a common factor `c`. Then some continuous nowhere
vanishing vector field agrees with `V` outside the open balls. -/
theorem exists_continuous_ne_zero_of_zeroSign_eq [I.Boundaryless] [T2Space M]
    [IsManifold I 1 M] [Finite ι] (hd : 3 ≤ d) {V : ∀ x : M, TangentSpace I x}
    (hV : Continuous fun x ↦ (V x : TangentBundle I M))
    (hzero : ∀ x, V x = 0 ↔ x ∈ criticalPoints I f) (hdet : ∀ x, V x = 0 → zeroDet I V x ≠ 0)
    {c : ℤ} (hsign : ∀ x, V x = 0 → zeroSign I V x = c * (-1) ^ manifoldMorseIndex I f x) :
    ∃ W : ∀ x : M, TangentSpace I x, Continuous (fun x ↦ (W x : TangentBundle I M)) ∧
      (∀ x, W x ≠ 0) ∧ ∀ x ∉ B.support, W x = V x := by
  refine exists_continuous_ne_zero_of_finsum_zeroSign_eq_zero hd B.isLocalDiffeomorph_toFun
    B.injective_toFun B.pairwise_disjoint hV hdet
    (fun x hx ↦ B.criticalPoints_subset ((hzero x).1 hx)) fun i ↦ ?_
  obtain ⟨x, y, hxy, hodd⟩ := B.exists_inter_criticalPoints i
  have hset : B.toFun i '' ball 0 1 ∩ {x | V x = 0} = {x, y} := by
    rw [← hxy]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, hzero]
  have hmem {z : M} (hz : z ∈ ({x, y} : Set M)) : V z = 0 :=
    (hzero z).2 (hxy ▸ hz : z ∈ _ ∩ criticalPoints I f).2
  -- The two critical points are distinct, and the field has opposite indices at them.
  have hne : x ≠ y := by
    rintro rfl
    exact Nat.not_odd_iff_even.2 (Even.add_self _) hodd
  rw [hset, finsum_mem_pair hne, hsign x (hmem (by simp)), hsign y (hmem (by simp)), ← mul_add]
  rcases Nat.even_or_odd (manifoldMorseIndex I f x) with h | h
  · rw [h.neg_one_pow, ((Nat.odd_add'.1 hodd).2 h).neg_one_pow, add_neg_cancel, mul_zero]
  · rw [h.neg_one_pow, ((Nat.odd_add.1 hodd).1 h).neg_one_pow, neg_add_cancel, mul_zero]

/-- The differential of `f` does not vanish outside the open balls. -/
theorem mvfderiv_ne_zero_of_notMem_support {x : M} (hx : x ∉ B.support) : mvfderiv I f x ≠ 0 :=
  fun h ↦ hx (B.criticalPoints_subset (mem_criticalPoints.2 h))

/-- Each embedding of a system of cancelling balls is an open embedding of `ℝᵈ`. -/
theorem isOpenEmbedding_toFun (i : ι) : IsOpenEmbedding (B.toFun i) :=
  (B.isLocalDiffeomorph_toFun i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (B.injective_toFun i)

/-- The open balls are open subsets of the manifold. -/
theorem isOpen_image_ball (i : ι) : IsOpen (B.toFun i '' ball 0 1) :=
  (B.isOpenEmbedding_toFun i).isOpenMap _ isOpen_ball

private theorem isEmbedding_restrict_closedBall (i : ι) :
    IsEmbedding fun z : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ B.toFun i z :=
  (B.isOpenEmbedding_toFun i).isEmbedding.comp .subtypeVal

private theorem pairwise_disjoint_range_restrict_closedBall :
    Pairwise (Disjoint on fun i ↦
      range fun z : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ B.toFun i z) := by
  simpa only [image_eq_range] using B.pairwise_disjoint

/-- Inside one of the balls, read in `ℝᵈ` with `d ≥ 2`, there is a ball around its critical points
which is mapped to `U`, when these points lie in a preconnected set `K ⊆ U` inside the ball. -/
private theorem exists_ball_subset_inter (hd : 2 ≤ d) (i : ι) {U K : Set M} (hU : IsOpen U)
    (hK : IsPreconnected K) (hcrit : B.toFun i '' ball 0 1 ∩ criticalPoints I f ⊆ K)
    (hKB : K ⊆ B.toFun i '' ball 0 1) (hKU : K ⊆ U) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsLocalDiffeomorph (𝓡 d) (𝓡 d) 1 φ ∧ Injective φ ∧
        range φ ⊆ ball 0 1 ∩ B.toFun i ⁻¹' U ∧
          B.toFun i ⁻¹' criticalPoints I f ∩ ball 0 1 ⊆ φ '' ball 0 1 := by
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; exact hd)
  set κ := B.toFun i
  have hκ : IsOpenEmbedding κ := B.isOpenEmbedding_toFun i
  obtain ⟨x, y, hxy, -⟩ := B.exists_inter_criticalPoints i
  obtain ⟨⟨z, hz, rfl⟩, hzc⟩ : x ∈ κ '' ball 0 1 ∩ criticalPoints I f := hxy ▸ mem_insert x {y}
  -- The preimage of `K` lies in one component of the preimage of `U` in the ball.
  have hV : IsOpen (ball 0 1 ∩ κ ⁻¹' U) := isOpen_ball.inter (hU.preimage hκ.continuous)
  have hKV : κ ⁻¹' K ⊆ ball 0 1 ∩ κ ⁻¹' U := fun w hw ↦
    ⟨hκ.injective.mem_set_image.1 (hKB hw), hKU hw⟩
  have hzK : z ∈ κ ⁻¹' K := hcrit ⟨mem_image_of_mem κ hz, hzc⟩
  have hKC : κ ⁻¹' K ⊆ connectedComponentIn (ball 0 1 ∩ κ ⁻¹' U) z :=
    (hK.preimage_of_isOpenMap hκ.injective hκ.isOpenMap
      (hKB.trans (image_subset_range _ _))).subset_connectedComponentIn hzK hKV
  have hfin : (κ ⁻¹' criticalPoints I f ∩ ball 0 1).Finite := by
    refine Set.Finite.of_finite_image (f := κ) (Set.Finite.subset (s := {κ z, y}) (by simp) ?_)
      hκ.injective.injOn
    rw [← hxy, image_preimage_inter, inter_comm]
  obtain ⟨φ, hφ, hφi, hφC, hφc⟩ := exists_isLocalDiffeomorph_subset_image_ball_of_isPreconnected
    (n := 2) (m := 1) hdim le_rfl (by norm_num [one_add_one_eq_two])
    hV.connectedComponentIn isPreconnected_connectedComponentIn ⟨z, hKC hzK⟩ hfin
    fun w hw ↦ hKC (hcrit ⟨mem_image_of_mem κ hw.2, hw.1⟩)
  exact ⟨φ, hφ, hφi, hφC.trans (connectedComponentIn_subset _ _), hφc⟩

/-- **Shrinking cancelling balls.** Let `U i` be open sets, and suppose that the critical points in
the `i`-th ball lie in a preconnected set `K i` contained in this ball and in `U i`. If the
dimension is at least two, there are cancelling balls whose `i`-th ball is contained in the `i`-th
ball of `B` and in `U i`. -/
theorem exists_image_ball_subset (hd : 2 ≤ d) {U K : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsPreconnected (K i))
    (hcrit : ∀ i, B.toFun i '' ball 0 1 ∩ criticalPoints I f ⊆ K i)
    (hKB : ∀ i, K i ⊆ B.toFun i '' ball 0 1) (hKU : ∀ i, K i ⊆ U i) :
    ∃ C : CancellingBalls I f d ι,
      ∀ i, C.toFun i '' ball 0 1 ⊆ B.toFun i '' ball 0 1 ∩ U i := by
  choose φ hφ hφi hφr hφc using fun i ↦
    B.exists_ball_subset_inter hd i (hU i) (hK i) (hcrit i) (hKB i) (hKU i)
  have hsub (i : ι) (A : Set (EuclideanSpace ℝ (Fin d))) :
      (B.toFun i ∘ φ i) '' A ⊆ B.toFun i '' ball 0 1 := by
    rw [image_comp]
    exact image_mono ((image_subset_range _ _).trans ((hφr i).trans inter_subset_left))
  -- The new balls contain the same critical points.
  have hinter (i : ι) : (B.toFun i ∘ φ i) '' ball 0 1 ∩ criticalPoints I f =
      B.toFun i '' ball 0 1 ∩ criticalPoints I f := by
    refine subset_antisymm (inter_subset_inter_left _ (hsub i _)) ?_
    rintro _ ⟨⟨w, hw, rfl⟩, hwc⟩
    obtain ⟨v, hv, rfl⟩ := hφc i ⟨hwc, hw⟩
    exact ⟨⟨v, hv, rfl⟩, hwc⟩
  refine ⟨{
    toFun := fun i ↦ B.toFun i ∘ φ i
    isLocalDiffeomorph_toFun := fun i z ↦ (hφ i z).comp (hg := B.isLocalDiffeomorph_toFun i _)
    injective_toFun := fun i ↦ (B.injective_toFun i).comp (hφi i)
    pairwise_disjoint := fun i j hij ↦ (B.pairwise_disjoint hij).mono
      ((hsub i _).trans (image_mono ball_subset_closedBall))
      ((hsub j _).trans (image_mono ball_subset_closedBall))
    exists_inter_criticalPoints := fun i ↦ by
      simpa only [hinter i] using B.exists_inter_criticalPoints i
    criticalPoints_subset := fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (B.criticalPoints_subset hx)
      exact mem_iUnion.2 ⟨i, ((hinter i).ge ⟨hi, hx⟩).1⟩ }, fun i ↦ subset_inter (hsub i _) ?_⟩
  rintro _ ⟨w, -, rfl⟩
  exact (hφr i (mem_range_self w)).2

/-- The union of the open balls is open. -/
theorem isOpen_support : IsOpen B.support :=
  isOpen_iUnion fun i ↦ (B.isLocalDiffeomorph_toFun i).isOpenMap _ isOpen_ball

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
  exact B.exists_continuous_ne_zero_of_zeroSign_eq hd
    (Manifold.mdifferentiable_mgradient (hf.contMDiff.of_le (by norm_num))).continuous
    (fun x ↦ by rw [mem_criticalPoints, Manifold.mgradient_eq_zero_iff])
    (fun x ↦ hf.zeroDet_mgradient_ne_zero) (c := 1)
    fun x hx ↦ by rw [hf.zeroSign_mgradient hx, one_mul]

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
  refine VectorFieldClass.ofModification_eq_mk B.isEmbedding_restrict_closedBall (fun i ↦ ?_)
    B.pairwise_disjoint_range_restrict_closedBall ?_ _ hW hW₀ h
  · simpa only [image_restrict_closedBall] using B.isOpen_image_ball i
  · simp only [image_restrict_closedBall, B.support_def]

/-! ### Independence of the metric -/

/-- **The class can be computed from any gradient-like vector field.** For a nonempty family of
balls, every continuous nowhere vanishing vector field along which `f` increases outside the open
balls represents `TauCeti.CancellingBalls.vectorFieldClass`, although it need not be the gradient of
`f` there. -/
theorem vectorFieldClass_eq_mk_of_forall_mvfderiv_pos [Nonempty ι] (B : CancellingBalls I f 3 ι)
    (hf : IsMorse I f) {W : ∀ x : M, TangentSpace I x}
    (hW : Continuous fun x ↦ (W x : TangentBundle I M)) (hW₀ : ∀ x, W x ≠ 0)
    (h : ∀ x ∉ B.support, 0 < mvfderiv I f x (W x)) : B.vectorFieldClass hf = .mk hW hW₀ := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hV, hV₀, hVf⟩ := B.exists_continuous_ne_zero le_rfl hf
  rw [B.vectorFieldClass_eq_mk hf hV hV₀ hVf]
  refine VectorFieldClass.mk_eq_mk_of_forall_notMem_iUnion_ball_not_sameRay_neg
    B.isEmbedding_restrict_closedBall (fun i ↦ ?_) B.pairwise_disjoint_range_restrict_closedBall
    hV hV₀ hW hW₀ fun x hx hray ↦ ?_
  · simpa only [image_restrict_closedBall] using B.isOpen_image_ball i
  · simp only [image_restrict_closedBall, ← B.support_def] at hx
    -- The function `f` increases along the gradient, so the two fields are not opposite.
    have hpos : 0 < mvfderiv I f x (V x) := hVf x hx ▸
      Manifold.mvfderiv_apply_mgradient_pos_iff.2 (B.mvfderiv_ne_zero_of_notMem_support hx)
    obtain ⟨r, s, hr, hs, hrs⟩ := hray.exists_pos (hV₀ x) (neg_ne_zero.2 (hW₀ x))
    have := congrArg (mvfderiv I f x) hrs
    simp only [map_smul, map_neg, smul_eq_mul] at this
    nlinarith [mul_pos hr hpos, mul_pos hs (h x hx)]

/-! ### Independence of the balls -/

/-- **Smaller cancelling balls give the same class.** If the union of the open balls of `B'` is
contained in the union of the open balls of `B`, then `B'` and `B` give the same class. -/
theorem vectorFieldClass_eq_of_support_subset {ι' : Type*} [Finite ι']
    (B : CancellingBalls I f 3 ι) (B' : CancellingBalls I f 3 ι') (hf : IsMorse I f)
    (h : B'.support ⊆ B.support) : B'.vectorFieldClass hf = B.vectorFieldClass hf := by
  obtain ⟨W, hW, hW₀, hWf⟩ := B'.exists_continuous_ne_zero le_rfl hf
  rw [B'.vectorFieldClass_eq_mk hf hW hW₀ hWf,
    B.vectorFieldClass_eq_mk hf hW hW₀ fun x hx ↦ hWf x (notMem_subset h hx)]

/-- **The class does not depend on the balls.** Let `B` and `B'` be two systems of cancelling balls
for the Morse function `f`. Suppose that the critical points in each ball of `B` lie in a
preconnected set `K i` contained in that ball and in some ball of `B'`: for example, `K i` is a
trajectory of the gradient joining the two critical points, with its endpoints. Then `B` and `B'`
give the same class. -/
theorem vectorFieldClass_eq_of_isPreconnected {ι' : Type*} [Finite ι']
    (B : CancellingBalls I f 3 ι) (B' : CancellingBalls I f 3 ι') (hf : IsMorse I f)
    {K : ι → Set M} (hK : ∀ i, IsPreconnected (K i))
    (hcrit : ∀ i, B.toFun i '' ball 0 1 ∩ criticalPoints I f ⊆ K i)
    (hKB : ∀ i, K i ⊆ B.toFun i '' ball 0 1) (hKB' : ∀ i, ∃ j, K i ⊆ B'.toFun j '' ball 0 1) :
    B.vectorFieldClass hf = B'.vectorFieldClass hf := by
  choose j hj using hKB'
  obtain ⟨C, hC⟩ := B.exists_image_ball_subset (by norm_num)
    (fun i ↦ B'.isOpen_image_ball (j i)) hK hcrit hKB hj
  rw [← B.vectorFieldClass_eq_of_support_subset C hf, B'.vectorFieldClass_eq_of_support_subset C hf]
  · rw [C.support_def, B'.support_def]
    exact iUnion_subset fun i ↦ ((hC i).trans inter_subset_right).trans
      (subset_iUnion (fun j ↦ B'.toFun j '' ball 0 1) (j i))
  · rw [C.support_def, B.support_def]
    exact iUnion_mono fun i ↦ (hC i).trans inter_subset_left

end CancellingBalls

section Metric

variable {I} {f : M → ℝ} {ι : Type*} [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I 2 M] [Finite ι] [Nonempty ι]

/-- **The class does not depend on the metric.** For two `C¹` Riemannian metrics on `M`, the
gradients of the Morse function `f`, modified inside the same nonempty family of cancelling balls,
have the same class. -/
theorem CancellingBalls.vectorFieldClass_eq_of_contMDiffRiemannianMetric
    (B : CancellingBalls I f 3 ι) (hf : IsMorse I f)
    (g g' : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x)) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     B.vectorFieldClass hf) =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
      B.vectorFieldClass hf := by
  -- A modification of the gradient for `g'` is gradient-like, so it computes both classes.
  obtain ⟨W, hW, hW₀, hpos, hWg'⟩ : ∃ (W : ∀ x : M, TangentSpace I x)
      (hW : Continuous fun x ↦ (W x : TangentBundle I M)) (hW₀ : ∀ x, W x ≠ 0),
      (∀ x ∉ B.support, 0 < mvfderiv I f x (W x)) ∧
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
         B.vectorFieldClass hf) = .mk hW hW₀ := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    obtain ⟨W, hW, hW₀, hWf⟩ := B.exists_continuous_ne_zero le_rfl hf
    refine ⟨W, hW, hW₀, fun x hx ↦ ?_, B.vectorFieldClass_eq_mk hf hW hW₀ hWf⟩
    exact hWf x hx ▸
      Manifold.mvfderiv_apply_mgradient_pos_iff.2 (B.mvfderiv_ne_zero_of_notMem_support hx)
  rw [hWg']
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact B.vectorFieldClass_eq_mk_of_forall_mvfderiv_pos hf hW hW₀ hpos

end Metric

end TauCeti
