/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Cell
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import TauCeti.Geometry.Manifold.Morse.Sphere.Sweep

/-!
# Chain systems of the fundamental classes on the sphere

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, with its maximum at the north pole `p = v` and its minimum at the south pole
`q = -v`. No trajectory of the height function breaks, so every trajectory space `L(x, y)` is a
closed manifold of dimension `ind x - ind y - 1`, and `L(p, q) ≅ Sⁿ⁻¹`. A fundamental class of
the sphere `Sⁿ⁻¹` (`TauCeti.exists_isFundamentalClass_sphere`), carried along this homeomorphism,
is a fundamental class of `L(p, q)` relative to its (empty) boundary, with coefficients in any ring
`k`, `ℤ` included (`TauCeti.IsAdaptedPseudoGradient.`
`exists_isFundamentalClassRel_morseBrokenTrajectorySpace_sphereHeight`).
So with coefficients in any commutative ring every `L(x, y)` with `ind y < ind x` has a
fundamental class relative to its boundary, and some twisting chain system represents these
classes
(`TauCeti.IsAdaptedPseudoGradient.exists_isRepresenting_isFundamentalClassRel_sphereHeight`).

The theorems on the DG Morse complex of the sphere take a twisting chain system `S` together with a
class `μ` of `L(p, q)`, represented by the chain of `S` from the north to the south pole and
generating the local homology of `L(p, q)` at some trajectory `t`: the fibration theorem
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`), its form
with the cell chain system of the sphere, the computation of the DG Morse homology with
coefficients in the loop chains, the characterization of the classes living over the fundamental
class and the comparison of the index spectral sequence with the Serre spectral sequence. The
fundamental classes provide these data
(`TauCeti.IsAdaptedPseudoGradient.exists_isRepresentingChain_and_span_eq_top_sphereHeight`): the
trajectory space `L(p, q)` is not empty, since every point off the poles lies on a trajectory from
the north to the south pole
(`TauCeti.IsAdaptedPseudoGradient.nonempty_morseBrokenTrajectorySpace_sphereHeight`), and a
fundamental class generates the local homology at each of its points.

So, with coefficients in any commutative ring, the fibration theorem for the height function of the
sphere holds for a twisting chain system chosen on the trajectory spaces themselves, with no
hypothesis on chains:
for every map `θ` homotopic to the identity sending the poles to the base point, some twisting
chain system makes the Morse fibration comparison `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` a
quasi-isomorphism for every map `p' : Z → Sⁿ` (`TauCeti.IsAdaptedPseudoGradient.`
`exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight`), the chain
system representing the fundamental classes. Such a map `θ` exists by
`Set.Finite.exists_homotopicRel_id_apply_eq`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isFundamentalClassRel_morseBrokenTrajectorySpace_sphereHeight`: the trajectory space
  `L(v, -v) ≅ Sⁿ⁻¹` has a fundamental class relative to its boundary, over every ring.
* `exists_isRepresenting_isFundamentalClassRel_sphereHeight`: some twisting chain system
  represents fundamental classes of the trajectory spaces, over every commutative ring.
* `exists_isRepresentingChain_and_span_eq_top_sphereHeight`: the chain from the north to the south
  pole of such a chain system represents a class generating the local homology of `L(p, q)` at a
  trajectory, the hypothesis of the theorems on the DG Morse complex of the sphere.
* `exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight`: the
  fibration theorem for the height function of the sphere, with a twisting chain system on the
  trajectory spaces and no hypothesis on chains, over every commutative ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 7
  (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* A. Hatcher, *Algebraic Topology*, Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The hypotheses of the theorems on the DG Morse complex of the sphere -/

/-- A representing chain of a fundamental class relative to `A` represents a fundamental class
relative to any set equal to `A`, in any degree equal to its own. -/
private theorem exists_isRepresentingChain_isFundamentalClassRel_of_eq {k : Type} [CommRing k]
    {Y : TopCat.{0}} {A A' : Set Y} (hA : A = A') {d d' : ℕ} (hd : d = d')
    {a : normalizedCubicalChainAlgebra Y k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology d}
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) :
    ∃ μ' : ((TopPair.ofSubset A').cubicalChainComplex k).homology d',
      IsRepresentingChain a μ' ∧ IsFundamentalClassRel μ' := by
  subst hA hd
  exact ⟨μ, ha, hμ⟩

/-! ### Fundamental classes over every ring -/

section Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (finrank ℝ E = m + 2 + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}

/-- **The trajectory space of the sphere has a fundamental class over every ring.** For a
pseudo-gradient adapted to the height function on `Sⁿ`, `n = m + 2`, and a family `c` of levels
dense between the heights of the poles, the space `L(v, -v)` of trajectories from the north to
the south pole is homeomorphic to the sphere `Sⁿ⁻¹`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_morseBrokenTrajectorySpace_sphereHeight`),
so with coefficients in any ring `k`, `ℤ` included, it has a fundamental class relative to its
(empty) boundary. -/
theorem exists_isFundamentalClassRel_morseBrokenTrajectorySpace_sphereHeight (k : Type) [Ring k]
    (hdense : Ioo (sphereHeight v (-v)) (sphereHeight v v) ⊆ closure (range c)) :
    ∃ ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c v (-v)))
        (hX.morseBrokenTrajectorySpaceBoundary c v (-v))).cubicalChainComplex k).homology (m + 1),
      IsFundamentalClassRel ν := by
  -- Some level lies strictly between the heights of the poles.
  have h0 : (0 : ℝ) ∈ Ioo (sphereHeight v (-v)) (sphereHeight v v) := by
    rw [sphereHeight_self, sphereHeight_neg_self]
    norm_num
  obtain ⟨_, hi, i, rfl⟩ := mem_closure_iff_nhds.1 (hdense h0) _ (isOpen_Ioo.mem_nhds h0)
  -- The trajectory space is the unit sphere of `(ℝ ∙ v)ᗮ`, of dimension `m + 2`.
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_morseBrokenTrajectorySpace_sphereHeight c ⟨i, hi⟩
  obtain ⟨μ, hμ⟩ := exists_isFundamentalClass_sphere
    (Submodule.finrank_orthogonal_span_singleton (n := m + 2) (ne_zero_of_mem_unit_sphere v)) k
  exact (hμ.map_homeomorph Φ.symm).exists_isFundamentalClassRel
    (hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_self_neg_eq_empty c)

/-- **Representing chain systems of the fundamental classes on the sphere, over every ring.** For
every pseudo-gradient adapted to the height function on `Sⁿ`, `n = m + 2`, and coefficients in any
commutative ring `k`, `ℤ` included, every trajectory space `L(x, y)` with `ind y < ind x` has a
fundamental class `μ x y` relative to its (empty) boundary, and some twisting chain system
represents these classes. The only such trajectory space is `L(v, -v) ≅ Sⁿ⁻¹`. -/
theorem exists_isRepresenting_isFundamentalClassRel_sphereHeight
    (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
    (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
      Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
    [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] (k : Type) [CommRing k] :
    ∃ μ : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) -
            manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y - 1).toNat,
      (∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
        manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y <
          manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
            (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ := by
  -- Choose a fundamental class wherever there is one; representing chain systems exist for every
  -- family of classes.
  refine ⟨fun x y ↦ Classical.epsilon fun ν ↦ IsFundamentalClassRel ν, fun x y hxy ↦ ?_,
    exists_isRepresenting_sphereHeight hX hc hdense _⟩
  refine Classical.epsilon_spec ?_
  -- The critical points are the poles, and only the north pole has a larger index than another
  -- critical point, the south pole.
  have hcrit (z : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
      (z : sphere (0 : E) 1) = v ∨ (z : sphere (0 : E) 1) = -v :=
    (mfderiv_sphereHeight_eq_zero_iff v z).1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property)
  obtain hx | hx := hcrit x
  · obtain hy | hy := hcrit y
    · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_self hx,
        manifoldMorseIndex_sphereHeight_of_coe_eq_self hy] at hxy
      exact absurd hxy (lt_irrefl _)
    · have hd : ((m + 2 : ℕ) - (0 : ℕ) - 1 : ℤ).toNat = m + 1 := by omega
      rw [hx, hy, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg, hd]
      exact exists_isFundamentalClassRel_morseBrokenTrajectorySpace_sphereHeight hX k
        (by simpa only [hx, hy] using hdense x y)
  · rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hx] at hxy
    exact absurd hxy (Nat.not_lt_zero _)

end Ring

section Poles

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v) (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
include hp hq hdense

omit [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] hdense in
/-- The Morse index of the south pole is smaller than that of the north pole. -/
private theorem manifoldMorseIndex_lt_sphereHeight :
    manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q <
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p := by
  simp only [hp, hq, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
  omega

omit [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] hdense in
/-- The trajectory space `L(p, q)` from the north to the south pole has dimension `m + 1`. -/
private theorem toNat_manifoldMorseIndex_sub_sphereHeight :
    ((manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p : ℤ) -
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q - 1).toNat = m + 1 := by
  simp only [hp, hq, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
  omega

/-- **The data of a fundamental class of `L(p, q)`.** Let `S` be a twisting chain system on the
trajectory spaces of the height function on `Sⁿ`, `n = m + 2`, representing classes `μ` with
`μ p q` a fundamental class of `L(p, q)` relative to its (empty) boundary. Then the chain of `S`
from the north to the south pole represents a class of `H_{m+1}(L(p, q), L(p, q) ∖ L°(p, q))`, the
homology relative to the complement of the unbroken trajectories, which generates the local
homology of `L(p, q)` at some unbroken trajectory `t`. These are the hypotheses on `S` of the
theorems on the DG Morse complex of the sphere, such as the fibration theorem
(`TauCeti.IsAdaptedPseudoGradient.`
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`). -/
theorem exists_isRepresentingChain_and_span_eq_top_sphereHeight
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    {μ : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) -
          manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y - 1).toNat}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hμ : IsFundamentalClassRel (μ p q)) :
    ∃ μ' : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
          hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1),
      IsRepresentingChain (S.chain p q) μ' ∧
        ∃ t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ,
          (k ∙ localHomologyRestriction (ModuleCat.of k k)
            (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
              ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ')) = ⊤ := by
  have hind := manifoldMorseIndex_lt_sphereHeight hp hq
  obtain ⟨μ', hμ'S, hμ'⟩ := exists_isRepresentingChain_isFundamentalClassRel_of_eq
    (A' := (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
      hX.morseBrokenTrajectorySpace c p q))ᶜ) (d' := m + 1)
    (by rw [Subtype.range_coe, compl_compl])
    (toNat_manifoldMorseIndex_sub_sphereHeight hp hq)
    ((TwistingChainSystem.isRepresenting_iff S μ).1 hS p q (by exact_mod_cast hind)) hμ
  -- Every trajectory is unbroken, and some trajectory exists.
  obtain ⟨w⟩ : Nonempty (hX.morseBrokenTrajectorySpace c p q) := by
    rw [hp, hq]
    exact hX.nonempty_morseBrokenTrajectorySpace_sphereHeight
      (by simpa only [hp, hq] using hdense p q) (by omega)
  have hw : w ∈ (hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ := by
    rw [hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property), compl_empty]
    exact mem_univ w
  exact ⟨μ', hμ'S, ⟨w, hw⟩, (isFundamentalClassRel_compl_range_iff μ').1 hμ' ⟨w, hw⟩⟩

/-- **The fibration theorem for the height function of the sphere, with no hypothesis on chains**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, for `B = Sⁿ`, `n = m + 2`). Let `p` and `q`
be the north and south poles, as critical points, `θ` a map homotopic to the identity sending them
to the pole `b = spherePolePoint h` of the two-cell decomposition, and `k` any commutative ring,
`ℤ` included. Then some twisting chain system `S` on the trajectory spaces, representing a
fundamental class of `L(p, q) ≅ Sⁿ⁻¹`, with the cell chain system
`TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem` over it, makes the Morse fibration
comparison `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` a quasi-isomorphism for every map `p' : Z → Sⁿ` and
every CW structure on the sphere: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`,
is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight
    [Countable κ]
    {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
    (hθh : θ.Homotopic (ContinuousMap.id _)) (K : Type*) :
    ∃ S : TwistingChainSystem
        (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
          (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) k,
      ∀ {W : Set (sphere (0 : EuclideanSpace ℝ ι) 1)} [Topology.CWComplex W], W = univ →
      ∀ (_ : ∀ (n : ℕ) (j : Topology.RelCWComplex.cell W n),
          MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)
            (Topology.RelCWComplex.map n j 0))
        {Z : Type} [TopologicalSpace Z] {p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)}
        (u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
          cubicalChainModule (MooreReplacement.Fiber p' (spherePolePoint h))
            (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k)
        (w : cubicalChainModule (MooreReplacement p') K k),
        RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
              (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u = 0 →
        hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
            hdense hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u =
          cubicalChainModuleDifferential (MooreReplacement p') K k w →
        ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
              (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u' =
              u ∧
          hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
              hdense hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u' +
            cubicalChainModuleDifferential (MooreReplacement p') K k w' = w := by
  obtain ⟨μ, hμ, S, hS⟩ :=
    exists_isRepresenting_isFundamentalClassRel_sphereHeight hX hc hdense k
  obtain ⟨μ', hμ'S, t, hμ'⟩ := exists_isRepresentingChain_and_span_eq_top_sphereHeight hp hq hX
    hc hdense hS (hμ p q (manifoldMorseIndex_lt_sphereHeight hp hq))
  refine ⟨S, fun hW τ ↦ ?_⟩
  intro Z _ p' u w hu hw
  exact
   exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeightCellChainSystem
    hp hq h hX hc hdense hθ S K hθh hμ'S t hμ' hW τ u w hu hw

end Poles

end IsAdaptedPseudoGradient

end TauCeti
