/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Orientation.Quotient

/-!
# Degrees of finite quotient coverings

An orientation-preserving quotient covering by a finite group has local degree equal to the
order of the group. An orientation-preserving deck transformation has local degree one. The same
formulas hold for the homological degree on a nonempty target and for fundamental classes over an
arbitrary commutative coefficient ring.

For a smooth free properly discontinuous action, the existing `degree_quotientMk` theorem computes
the degree of the orbit projection relative to the descended orientation.

## Main declarations

* `TauCeti.Manifold.Orientation.localDegree_quotient`: the local degree of an oriented finite
  quotient projection is the group order.
* `TauCeti.Manifold.Orientation.homologicalDegree_quotient`: the corresponding homological degree.
* `TauCeti.Manifold.Orientation.map_fundamentalClassOver_quotient`: the quotient projection sends
  the fundamental class to the group order times the quotient fundamental class.
* `TauCeti.Manifold.Orientation.map_fundamentalClassOver_deckMap`: an orientation-preserving deck
  transformation fixes the fundamental class.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Set Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I 1 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [ChartedSpace F N] [IsManifold J 1 N]
  {n : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)
  (o : Manifold.Orientation I M (Fin (n + 1))) (o' : Manifold.Orientation J N (Fin (n + 1)))
  {G : Type*} [Group G] [Fintype G] [MulAction G M]

/-- The local degree of an oriented finite quotient projection is the order of its group. -/
theorem localDegree_quotient (f : C(M, N)) (hq : IsQuotientCoveringMap f G)
    (hor : ∀ x, IsOrientationPreservingAt o o' f x) (y : N) :
    (o.toHomologicalOrientation hE).localDegree (o'.toHomologicalOrientation hF) hE f y =
      (Nat.card G : ℤ) := by
  have hf : (f ⁻¹' {y}).Finite := @Set.toFinite _ _ (hq.finite_fiber y)
  rw [HomologicalOrientation.localDegree_eq_sum_localIndex _ _ hE hF f hf]
  simp only [localIndex_toHomologicalOrientation_eq_one_of_isOrientationPreservingAt
    hE hF o o' f (hor _), Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Set.ncard_eq_toFinset_card (f ⁻¹' {y}) hf).symm.trans (hq.natCard_fiber y)

omit [T2Space N] [Fintype G] in
/-- An orientation-preserving deck transformation has local degree one. -/
theorem localDegree_deckMap {f : C(M, N)} (hq : IsQuotientCoveringMap f G)
    (s : G) (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) (y : M) :
    (o.toHomologicalOrientation hE).localDegree (o.toHomologicalOrientation hE) hE
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom y = 1 := by
  let g := IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s
  have hg : Function.Bijective g := MulAction.bijective s
  obtain ⟨x, rfl⟩ := hg.surjective y
  have hf : g.hom ⁻¹' {g x} = {x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hg.injective.eq_iff
  rw [HomologicalOrientation.localDegree_eq_localIndex _ _ hE hE g.hom hf]
  exact localIndex_toHomologicalOrientation_eq_one_of_isOrientationPreservingAt
    hE hE o o g.hom (hor x)

/-- The homological degree of an oriented finite quotient projection is the order of its group
when the target is nonempty. -/
theorem homologicalDegree_quotient [Nonempty N] (f : C(M, N))
    (hq : IsQuotientCoveringMap f G) (hor : ∀ x, IsOrientationPreservingAt o o' f x) :
    (o.toHomologicalOrientation hE).degree (o'.toHomologicalOrientation hF) hE f =
      (Nat.card G : ℤ) := by
  rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ‹Nonempty N›]
  exact localDegree_quotient hE hF o o' f hq hor _

omit [T2Space N] [Fintype G] in
/-- An orientation-preserving deck transformation has homological degree one when the cover is
nonempty. -/
theorem homologicalDegree_deckMap [Nonempty M] {f : C(M, N)}
    (hq : IsQuotientCoveringMap f G) (s : G)
    (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) :
    (o.toHomologicalOrientation hE).degree (o.toHomologicalOrientation hE) hE
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom = 1 := by
  rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ‹Nonempty M›]
  exact localDegree_deckMap hE o hq s hor _

section Compact

variable [CompactSpace M] [CompactSpace N]

open MonoidalCategory

/-- An oriented finite quotient projection sends the fundamental class to the group order times
the fundamental class of the quotient, over every commutative coefficient ring. -/
theorem map_fundamentalClassOver_quotient (k : Type) [CommRing k]
    (f : C(M, N)) (hq : IsQuotientCoveringMap f G)
    (hor : ∀ x, IsOrientationPreservingAt o o' f x) :
    (((singularHomologyFunctor (ModuleCat k) (n + 1)).obj (𝟙_ (ModuleCat k))).map
      (TopCat.ofHom f)).hom ((o.toHomologicalOrientation hE).fundamentalClassOver hE k) =
      (Nat.card G : ℤ) • (o'.toHomologicalOrientation hF).fundamentalClassOver hF k :=
  (o.toHomologicalOrientation hE).map_fundamentalClassOver_eq_smul_of_forall_localDegree
    (o'.toHomologicalOrientation hF) hE hF k f (Nat.card G)
    (localDegree_quotient hE hF o o' f hq hor)

omit [CompactSpace N] [T2Space N] [Fintype G] in
/-- An orientation-preserving deck transformation fixes the fundamental class over every
commutative coefficient ring. -/
theorem map_fundamentalClassOver_deckMap (k : Type) [CommRing k]
    {f : C(M, N)} (hq : IsQuotientCoveringMap f G)
    (s : G) (hor : ∀ x, IsOrientationPreservingAt o o
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom x) :
    (((singularHomologyFunctor (ModuleCat k) (n + 1)).obj (𝟙_ (ModuleCat k))).map
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s)).hom
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE k) =
      (o.toHomologicalOrientation hE).fundamentalClassOver hE k := by
  simpa only [one_zsmul, TopCat.ofHom_hom] using
    (o.toHomologicalOrientation hE).map_fundamentalClassOver_eq_smul_of_forall_localDegree
      (o.toHomologicalOrientation hE) hE hE k
      (IsQuotientCoveringMap.deckMap (p := TopCat.ofHom f) hq s).hom 1
      (localDegree_deckMap hE o hq s hor)

end Compact

end TauCeti.Manifold.Orientation

open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [LocallyCompactSpace M] [Group G] [MulAction G M]
  [ContMDiffConstSMul I ∞ G M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M]

local notation "π" => Quotient.mk (MulAction.orbitRel G M)

variable [BoundarylessManifold I (MulAction.orbitRel.Quotient G M)]
  [ConnectedSpace (MulAction.orbitRel.Quotient G M)]
  [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)]

/-- The proper smooth projection of a free, properly discontinuous action has degree equal to
the group order with respect to the orientation descended from the source. -/
theorem degree_quotientMk {k : ℕ} (o : Orientation I M (Fin k))
    (ho : ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x) (hp : IsProperMap π) :
    degree o (o.quotient ho) π = Nat.card G := by
  have hπ : IsLocalDiffeomorph I I ∞ π := isLocalDiffeomorph_quotientMk
  obtain ⟨y⟩ : Nonempty (MulAction.orbitRel.Quotient G M) := inferInstance
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [degree_eq_ncard_of_isOrientationPreservingAt o _ hπ.contMDiff hp (y := π x)
    (fun z _ ↦ o.isOrientationPreservingAt_quotientMk ho z), ← Nat.card_coe_set_eq]
  have hcover := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)
  exact congrArg Nat.cast (Nat.card_congr (hcover.fiberEquivGroup ⟨x, rfl⟩))

end TauCeti.Manifold.Orientation
