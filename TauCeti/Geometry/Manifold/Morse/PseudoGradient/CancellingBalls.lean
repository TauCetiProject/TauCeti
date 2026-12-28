/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.Morse.VectorFieldClass
import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.TrajectoryBall
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ZeroIndex

/-!
# Cancelling critical points along gradient trajectories

Let `X` be a pseudo-gradient adapted to a function `f` on a closed manifold `M`, and choose
trajectories of `X`, the `i`-th running from the critical point `p i` to the critical point `q i`,
such that every critical point is an endpoint of exactly one of them and the Morse indices of `p i`
and `q i` have opposite parity. The closed trajectories are disjoint compact sets, each contained in
an embedded ball, so there are disjoint balls around them, inside any given neighbourhoods. These
balls pair the critical points of `f`
(`TauCeti.IsAdaptedPseudoGradient.exists_cancellingBalls_orbit_subset`).

In each such ball the two zeros of `X` have opposite indices. So in dimension at least three `X` can
be changed inside the balls to a continuous nowhere vanishing vector field
(`TauCeti.CancellingBalls.exists_continuous_ne_zero_of_isAdaptedPseudoGradient`), and in particular
it can be changed to such a field by a modification supported in any given neighbourhoods of the
chosen trajectories (`TauCeti.IsAdaptedPseudoGradient.exists_continuous_ne_zero_eqOn_compl`).

This is the construction by which Ozsváth and Szabó associate a nowhere vanishing vector field with
an intersection point `x` of the two tori of a pointed Heegaard diagram of a three-manifold: the
chosen trajectories are those determined by `x`, joining the critical points of index two to those
of index one, and the one through the basepoint, joining the maximum to the minimum
(`TauCeti.IsAdaptedPseudoGradient.exists_cancellingBalls_option`). Here `X` decreases `f`, so it
points like `-∇f`, whereas Ozsváth and Szabó modify the ascending gradient `∇f`. The trajectories
and the balls are the same for both, but their nowhere vanishing field is the negative `-W` of a
field `W` obtained here (equivalently, a field obtained here for a pseudo-gradient adapted to
`-f`), so that `s_z(x)` is the class of `-W`, not that of `W`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_cancellingBalls_orbit_subset`: cancelling balls around
  the chosen trajectories exist.
* `TauCeti.CancellingBalls.exists_continuous_ne_zero_of_isAdaptedPseudoGradient`: an adapted
  pseudo-gradient can be made nowhere zero inside cancelling balls.
* `TauCeti.IsAdaptedPseudoGradient.exists_continuous_ne_zero_eqOn_compl`: it can be made nowhere
  zero by a modification near the chosen trajectories.
* `TauCeti.IsAdaptedPseudoGradient.exists_cancellingBalls_option`: cancelling balls on a
  three-manifold, around one trajectory from the maximum to the minimum and trajectories pairing the
  critical points of index two with those of index one.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  arXiv:math/0101206, Section 2.6.
* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
-/

public section

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {d : ℕ} {ι : Type*}

/-- **An adapted pseudo-gradient can be made nowhere zero inside cancelling balls.** Let `X` be a
pseudo-gradient adapted to a function `f` on a manifold of dimension `d ≥ 3`, whose critical points
are paired by finitely many cancelling balls. Then some continuous nowhere vanishing vector field
agrees with `X` outside the open balls. -/
theorem CancellingBalls.exists_continuous_ne_zero_of_isAdaptedPseudoGradient
    [Finite ι] (B : CancellingBalls 𝓘(ℝ, E) f d ι) (hd : 3 ≤ d)
    (hX : IsAdaptedPseudoGradient f X) :
    ∃ W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x,
      Continuous (fun x ↦ (W x : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ x, W x ≠ 0) ∧ ∀ x ∉ B.support, W x = X x := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  refine B.exists_continuous_ne_zero_of_zeroSign_eq hd hX.contMDiff.continuous
    (fun x ↦ by rw [hX.eq_zero_iff, mem_criticalPoints_iff_mfderiv_eq_zero])
    (fun x hx ↦ hX.zeroDet_ne_zero (hX.eq_zero_iff.1 hx)) (c := (-1) ^ finrank ℝ E) fun x hx ↦ ?_
  -- `(-1) ^ (n - k) = (-1) ^ n * (-1) ^ k`.
  rw [hX.zeroSign_eq (hX.eq_zero_iff.1 hx),
    ← pow_sub_mul_pow (-1 : ℤ) (manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := x)),
    mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [CompactSpace M] (hX : IsAdaptedPseudoGradient f X)
  {p q y : ι → M} {U : ι → Set M}

include hX in
/-- Finitely many trajectories suffice: a family of trajectories with disjoint pairs of endpoints is
finite, because the critical points of `f` are isolated. -/
private theorem finite_of_pairwise_disjoint (hp : ∀ i, y i ∈ hX.flow.unstableSet (p i))
    (hdisj : Pairwise (Disjoint on fun i ↦ ({p i, q i} : Set M))) : Finite ι := by
  have hinj : Injective p := fun i j hij ↦ by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (mem_insert (p i) _) (hij ▸ mem_insert (p j) _)
  have := hX.finite_criticalPoints.to_subtype
  exact Finite.of_injective
    (fun i ↦ (⟨p i, hX.mem_criticalPoints_of_mem_unstableSet (hp i)⟩ : criticalPoints 𝓘(ℝ, E) f))
    fun i j hij ↦ hinj (congrArg Subtype.val hij)

/-- **Cancelling balls around gradient trajectories.** Let `X` be a pseudo-gradient adapted to a
function `f` on a closed manifold of dimension `d`. Let `y i` be points on trajectories of `X`, from
`p i` to `q i`, such that every critical point of `f` is an endpoint of exactly one of the
trajectories, and the Morse indices of `p i` and `q i` have opposite parity. Then for all open sets
`U i` containing the closed trajectories, there are balls pairing the critical points of `f`, the
`i`-th of which contains the `i`-th closed trajectory and is contained in `U i`. -/
theorem exists_cancellingBalls_orbit_subset (hd : finrank ℝ E = d)
    (hp : ∀ i, y i ∈ hX.flow.unstableSet (p i)) (hq : ∀ i, y i ∈ hX.flow.stableSet (q i))
    (hodd : ∀ i, Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p i) + manifoldMorseIndex 𝓘(ℝ, E) f (q i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ ({p i, q i} : Set M)))
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ ⋃ i, {p i, q i}) (hU : ∀ i, IsOpen (U i))
    (hyU : ∀ i, insert (p i) (insert (q i) (hX.flow.orbit (y i))) ⊆ U i) :
    ∃ B : CancellingBalls 𝓘(ℝ, E) f d ι, ∀ i, range (B.toFun i) ⊆ U i ∧
      insert (p i) (insert (q i) (hX.flow.orbit (y i))) ⊆ B.toFun i '' ball 0 1 := by
  have := hX.finite_of_pairwise_disjoint hp hdisj
  set K : ι → Set M := fun i ↦ insert (p i) (insert (q i) (hX.flow.orbit (y i)))
  have hK (i : ι) : IsClosed (K i) := Flow.isClosed_insert_insert_orbit (hp i) (hq i)
  -- Disjoint open neighbourhoods of the closed trajectories.
  have hKd : Pairwise (Disjoint on fun i ↦ 𝓝ˢ (K i)) := fun i j hij ↦
    (SeparatedNhds.of_isCompact_isCompact (hK i).isCompact (hK j).isCompact
      (Flow.disjoint_insert_insert_orbit (hp i) (hq i) (hp j) (hq j) (hdisj hij))).disjoint_nhdsSet
  obtain ⟨V, hVK, hVd⟩ := hKd.exists_mem_filter_of_disjoint
  choose κ hκ hκi hκV hκK using fun i ↦
    hX.exists_isLocalDiffeomorph_insert_insert_orbit_subset_image_ball
      (F := EuclideanSpace ℝ (Fin d)) (by simp [hd]) (hp i) (hq i)
      ((hU i).inter isOpen_interior)
      (subset_inter (hyU i) (subset_interior_iff_mem_nhdsSet.2 (hVK i)))
  have hκV' (i : ι) (s : Set (EuclideanSpace ℝ (Fin d))) : κ i '' s ⊆ V i :=
    (image_subset_range _ _).trans ((hκV i).trans (inter_subset_right.trans interior_subset))
  have hpq (i : ι) : ({p i, q i} : Set M) ⊆ κ i '' ball 0 1 :=
    (insert_subset_insert (singleton_subset_iff.2 (mem_insert _ _))).trans (hκK i)
  refine ⟨{
    toFun := κ
    isLocalDiffeomorph_toFun i := (hκ i).of_le (by simp)
    injective_toFun := hκi
    pairwise_disjoint i j hij := (hVd hij).mono (hκV' i _) (hκV' j _)
    exists_inter_criticalPoints i := ⟨p i, q i, ?_, hodd i⟩
    criticalPoints_subset := hcrit.trans (iUnion_mono hpq) }, fun i ↦
      ⟨(hκV i).trans inter_subset_left, hκK i⟩⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_inter (hpq i) ?_)
  · -- A critical point in the `i`-th ball is an endpoint of some trajectory, hence of the `i`-th.
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcrit hx.2)
    obtain rfl | hij := eq_or_ne i j
    · exact hj
    · exact absurd (hκV' j _ (hpq j hj)) (disjoint_left.1 (hVd hij) (hκV' i _ hx.1))
  · rintro x (rfl | rfl)
    · exact hX.mem_criticalPoints_of_mem_unstableSet (hp i)
    · exact hX.mem_criticalPoints_of_mem_stableSet (hq i)

/-- **Cancelling the critical points along trajectories.** Let `X` be a pseudo-gradient adapted to a
function `f` on a closed manifold of dimension at least three. Let `y i` be points on trajectories
of `X`, from `p i` to `q i`, such that every critical point of `f` is an endpoint of exactly one of
the trajectories, and the Morse indices of `p i` and `q i` have opposite parity. Then for all open
sets `U i` containing the closed trajectories, some continuous nowhere vanishing vector field agrees
with `X` outside the union of the `U i`. -/
theorem exists_continuous_ne_zero_eqOn_compl (hd : 3 ≤ finrank ℝ E)
    (hp : ∀ i, y i ∈ hX.flow.unstableSet (p i)) (hq : ∀ i, y i ∈ hX.flow.stableSet (q i))
    (hodd : ∀ i, Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p i) + manifoldMorseIndex 𝓘(ℝ, E) f (q i)))
    (hdisj : Pairwise (Disjoint on fun i ↦ ({p i, q i} : Set M)))
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ ⋃ i, {p i, q i}) (hU : ∀ i, IsOpen (U i))
    (hyU : ∀ i, insert (p i) (insert (q i) (hX.flow.orbit (y i))) ⊆ U i) :
    ∃ W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x,
      Continuous (fun x ↦ (W x : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ x, W x ≠ 0) ∧ ∀ x ∉ ⋃ i, U i, W x = X x := by
  have := hX.finite_of_pairwise_disjoint hp hdisj
  obtain ⟨B, hB⟩ := hX.exists_cancellingBalls_orbit_subset rfl hp hq hodd hdisj hcrit hU hyU
  obtain ⟨W, hW, hW₀, hWX⟩ := B.exists_continuous_ne_zero_of_isAdaptedPseudoGradient hd hX
  refine ⟨W, hW, hW₀, fun x hx ↦ hWX x fun h ↦ hx ?_⟩
  rw [B.support_def] at h
  exact iUnion_mono (fun i ↦ (image_subset_range _ _).trans (hB i).1) h

/-- **The cancelling balls of a generator and a basepoint.** Let `X` be a pseudo-gradient adapted to
a function `f` on a closed three-manifold whose critical points are one point `a` of index `3`, one
point `b` of index `0`, distinct points `r i` of index `2` and distinct points `s i` of index `1`.
Let `z` lie on a trajectory of `X` from `a` to `b`, and `y i` on a trajectory from `r i` to `s i`.
Then every open set `U` containing these closed trajectories contains balls pairing the critical
points of `f`, one containing the closed trajectory of `z`, and one containing the closed trajectory
of `y i` for every `i`.

For a self-indexing `f` which defines a pointed Heegaard diagram, a choice of the trajectories
through `y i` is an intersection point of the two tori, and `z` is the basepoint. -/
theorem exists_cancellingBalls_option (hd : finrank ℝ E = 3) {a b z : M} {r s y : ι → M}
    {U : Set M} (ha : manifoldMorseIndex 𝓘(ℝ, E) f a = 3) (hb : manifoldMorseIndex 𝓘(ℝ, E) f b = 0)
    (hr : ∀ i, manifoldMorseIndex 𝓘(ℝ, E) f (r i) = 2)
    (hs : ∀ i, manifoldMorseIndex 𝓘(ℝ, E) f (s i) = 1) (hri : Injective r) (hsi : Injective s)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ {a, b} ∪ (range r ∪ range s))
    (hza : z ∈ hX.flow.unstableSet a) (hzb : z ∈ hX.flow.stableSet b)
    (hyr : ∀ i, y i ∈ hX.flow.unstableSet (r i)) (hys : ∀ i, y i ∈ hX.flow.stableSet (s i))
    (hU : IsOpen U) (hzU : insert a (insert b (hX.flow.orbit z)) ⊆ U)
    (hyU : ∀ i, insert (r i) (insert (s i) (hX.flow.orbit (y i))) ⊆ U) :
    ∃ B : CancellingBalls 𝓘(ℝ, E) f 3 (Option ι), (∀ o, range (B.toFun o) ⊆ U) ∧
      insert a (insert b (hX.flow.orbit z)) ⊆ B.toFun none '' ball 0 1 ∧
      ∀ i, insert (r i) (insert (s i) (hX.flow.orbit (y i))) ⊆ B.toFun (some i) '' ball 0 1 := by
  -- Points of different index are different.
  have hne {x x' : M} (h : manifoldMorseIndex 𝓘(ℝ, E) f x ≠ manifoldMorseIndex 𝓘(ℝ, E) f x') :
      x ≠ x' := fun h' ↦ h (congrArg _ h')
  obtain ⟨B, hB⟩ := hX.exists_cancellingBalls_orbit_subset (ι := Option ι)
    (p := fun o ↦ o.elim a r) (q := fun o ↦ o.elim b s) (y := fun o ↦ o.elim z y)
    (U := fun _ ↦ U) hd (Option.forall.2 ⟨hza, hyr⟩) (Option.forall.2 ⟨hzb, hys⟩)
    (Option.forall.2 ⟨by simp [ha, hb, Nat.odd_iff], fun i ↦ by simp [hr, hs, Nat.odd_iff]⟩)
    (by
      have h₁ (i : ι) : Disjoint ({a, b} : Set M) {r i, s i} := by
        refine disjoint_left.2 ?_
        rintro _ (rfl | rfl) (h | h) <;> refine hne ?_ h <;> simp [ha, hb, hr, hs]
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact h₁ j
      · exact (h₁ i).symm
      · refine disjoint_left.2 ?_
        rintro _ (rfl | rfl) (h | h)
        · exact hij (congrArg some (hri h))
        · exact hne (by simp [hr, hs]) h
        · exact hne (by simp [hr, hs]) h
        · exact hij (congrArg some (hsi h)))
    (hcrit.trans (union_subset (subset_iUnion_of_subset none Subset.rfl) (union_subset
      (range_subset_iff.2 fun i ↦ mem_iUnion.2 ⟨some i, mem_insert _ _⟩)
      (range_subset_iff.2 fun i ↦ mem_iUnion.2 ⟨some i, mem_insert_of_mem _ rfl⟩))))
    (fun _ ↦ hU) (Option.forall.2 ⟨hzU, hyU⟩)
  exact ⟨B, fun o ↦ (hB o).1, (hB none).2, fun i ↦ (hB (some i)).2⟩

end IsAdaptedPseudoGradient

end TauCeti
