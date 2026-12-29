/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Transfer.Cohomology
public import TauCeti.Geometry.Manifold.Degree.Quotient
public import TauCeti.LinearAlgebra.Eigenspace.Pairing

/-!
# Cup pairings of two-sheeted quotient coverings

For a quotient covering by a group of order two in characteristic different from two, pullback
identifies the base cohomology with the fixed eigenspace of a chosen nonidentity deck
transformation. If the projection sends the homology class defining the cover pairing to twice
the class defining the base pairing, the base pairing is one half of the cover pairing restricted
to that fixed eigenspace.

A self-map fixing the homology class, in particular such a deck transformation, preserves the
associated cup pairing. The general orthogonality theorem for eigenspaces of a pairing-preserving
endomorphism then makes the `1`- and `-1`-eigenspaces of its pullback orthogonal. For compact
oriented manifolds, orientation preservation supplies the required fundamental-class identities.
These conclusions hold in complementary degrees in every manifold dimension, not only in the
middle degree of a four-manifold.

## Main declarations

* `IsQuotientCoveringMap.singularCupPairing_eq_inv_two_mul_cohomologyEquivFixed` compares the base
  pairing with the cover pairing on the fixed eigenspace.
* `TopCat.singularCupPairing_eigenspace_one_neg_one_eq_zero` proves orthogonality of the `1`- and
  `-1`-eigenspaces of any self-map fixing the defining homology class.
* `singularCupPairing_fundamentalClassOver_eq_inv_two_mul_cohomologyEquivFixed` and
  `singularCupPairing_fundamentalClassOver_eigenspace_one_neg_one_eq_zero` specialize these
  results to manifold fundamental classes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.G, Proposition 3G.1.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, arXiv:1412.7744v2, §3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module MonoidalCategory

universe w

namespace IsQuotientCoveringMap

variable {k : Type w} [Field k] {E B : TopCat.{w}} {p : E ⟶ B}
  {G : Type*} [Group G] [MulAction G E]

/-- The base cup pairing is one half of the cover pairing restricted along the fixed-space
equivalence, whenever the defining homology class upstairs maps to twice the class downstairs. -/
theorem singularCupPairing_eq_inv_two_mul_cohomologyEquivFixed
    [Fintype G] (h : IsQuotientCoveringMap p G) (hcard : Fintype.card G = 2)
    {s : G} (hs : s ≠ 1) (h2 : (2 : k) ≠ 0) {a b n : ℕ} (hab : a + b = n)
    (μE : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).obj E)
    (μB : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).obj B)
    (hμ : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).map p).hom μE =
      (2 : k) • μB)
    (x : B.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) a)
    (y : B.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) b) :
    B.singularCupPairing k hab μB x y =
      (2 : k)⁻¹ * E.singularCupPairing k hab μE
        (h.cohomologyEquivFixed hcard hs h2 a x)
        (h.cohomologyEquivFixed hcard hs h2 b y) := by
  rw [h.cohomologyEquivFixed_apply_coe hcard hs h2,
    h.cohomologyEquivFixed_apply_coe hcard hs h2]
  have hpair := TopCat.singularCupPairing_singularCohomologyMap_of_map_eq_smul
    (k := k) p hab (2 : k) μE μB hμ x y
  calc
    B.singularCupPairing k hab μB x y =
        (2 : k)⁻¹ * ((2 : k) * B.singularCupPairing k hab μB x y) := by
      rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    _ = (2 : k)⁻¹ * E.singularCupPairing k hab μE
        (TopCat.singularCohomologyMap p a x) (TopCat.singularCohomologyMap p b y) := by
      rw [← hpair]

end IsQuotientCoveringMap

namespace TopCat

variable {k : Type w} [Field k] {E : TopCat.{w}}

/-- The `1`- and `-1`-eigenspaces of pullback along a self-map are orthogonal for a cup pairing
when the self-map fixes the defining homology class, in characteristic different from two. -/
theorem singularCupPairing_eigenspace_one_neg_one_eq_zero
    (h2 : (2 : k) ≠ 0) (f : E ⟶ E) {a b n : ℕ} (hab : a + b = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).obj E)
    (hμ : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).map f).hom μ = μ)
    (x : Module.End.eigenspace
      (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
        (k := k) (M := ModuleCat.of k k) f a)) 1)
    (y : Module.End.eigenspace
      (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
        (k := k) (M := ModuleCat.of k k) f b)) (-1)) :
    E.singularCupPairing k hab μ x y = 0 := by
  let F := ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) f a)
  let F' := ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) f b)
  let P := E.singularCupPairing k hab μ
  have hP : P.compl₁₂ F F' = (1 : k) • P := by
    ext u v
    simp only [LinearMap.compl₁₂_apply, one_smul, P, F, F']
    have hnat := TopCat.singularCupPairing_naturality (k := k) f hab μ u v
    rw [hμ] at hnat
    exact hnat
  exact P.apply_eq_zero_of_mem_maxGenEigenspace_of_compl₁₂_eq_smul hP
    (by
      intro hneg
      apply h2
      have hneg' : (-1 : k) = 1 := by simpa using hneg
      calc
        (2 : k) = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr hneg'.symm)
    (Module.End.eigenspace_le_maxGenEigenspace x.property)
    (Module.End.eigenspace_le_maxGenEigenspace y.property)

end TopCat

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I 1 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [ChartedSpace F N] [IsManifold J 1 N]
  [CompactSpace M] [CompactSpace N]
  {n a b : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)
  (o : Manifold.Orientation I M (Fin (n + 1))) (o' : Manifold.Orientation J N (Fin (n + 1)))
  {G : Type*} [Group G] [Fintype G] [MulAction G M]
  {f : C(M, N)} (hq : IsQuotientCoveringMap (TopCat.ofHom f) G)

/-- For an oriented two-sheeted quotient, the base pairing on complementary degrees is one half
of the cover pairing restricted to the fixed deck eigenspaces. -/
theorem singularCupPairing_fundamentalClassOver_eq_inv_two_mul_cohomologyEquivFixed
    (hab : a + b = n + 1) (hcard : Fintype.card G = 2) {s : G} (hs : s ≠ 1)
    (hor : ∀ x, IsOrientationPreservingAt o o' f x)
    (x : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ (𝟙_ (ModuleCat ℚ)) a)
    (y : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat ℚ)) ℚ (𝟙_ (ModuleCat ℚ)) b) :
    (TopCat.of N).singularCupPairing ℚ hab
        ((o'.toHomologicalOrientation hF).fundamentalClassOver hF ℚ) x y =
      (2 : ℚ)⁻¹ * (TopCat.of M).singularCupPairing ℚ hab
        ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ)
        (hq.cohomologyEquivFixed hcard hs (by norm_num) a x)
        (hq.cohomologyEquivFixed hcard hs (by norm_num) b y) := by
  apply hq.singularCupPairing_eq_inv_two_mul_cohomologyEquivFixed hcard hs (by norm_num)
    hab _ _
  have hμ := map_fundamentalClassOver_quotient hE hF o o' ℚ f hq hor
  rw [Nat.card_eq_fintype_card, hcard] at hμ
  simpa [two_zsmul, two_smul] using hμ

omit [CompactSpace N] [T2Space N] [Fintype G] in
/-- For an orientation-preserving deck transformation, the `1`- and `-1`-eigenspaces in
complementary degrees are orthogonal for the cup pairing against the fundamental class. -/
theorem singularCupPairing_fundamentalClassOver_eigenspace_one_neg_one_eq_zero
    (hab : a + b = n + 1) (s : G)
    (hor : ∀ x, IsOrientationPreservingAt o o (hq.deckMap s).hom x)
    (x : Module.End.eigenspace
      (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) (hq.deckMap s) a)) 1)
    (y : Module.End.eigenspace
      (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) (hq.deckMap s) b)) (-1)) :
    (TopCat.of M).singularCupPairing ℚ hab
      ((o.toHomologicalOrientation hE).fundamentalClassOver hE ℚ) x y = 0 := by
  apply TopCat.singularCupPairing_eigenspace_one_neg_one_eq_zero (by norm_num) (hq.deckMap s) hab _
  exact map_fundamentalClassOver_deckMap hE o ℚ hq s hor

end TauCeti.Manifold.Orientation
